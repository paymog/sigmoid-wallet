"""Check the released capability inventory against the CLIs and their evidence."""
import ast
from functools import cache
import json
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
CHAINS = {'base': 'base', 'bitcoin': 'btc', 'ethereum': 'eth', 'hyperevm': 'hype', 'solana': 'sol', 'hypercore': 'hype'}
PREFIX = {'base': 'evm', 'ethereum': 'evm', 'hyperevm': 'evm', 'solana': 'sol', 'hypercore': 'hyper'}
KINDS = {'base': ('native', 'erc20'), 'bitcoin': ('bip84', 'bip86', 'hardware', 'multisig'), 'ethereum': ('native', 'erc20'),
         'hyperevm': ('native', 'erc20'), 'solana': ('native', 'spl'), 'hypercore': ('spot',)}


def require(ok, where, error):
    if not ok:
        raise SystemExit(f'{where}: {error}')


def keys(obj, expected, where):
    require(isinstance(obj, dict), where, 'expected an object')
    difference = obj.keys() ^ set(expected)
    require(not difference, where, f'unknown or missing keys: {sorted(difference)}')


def strings(items, where):
    require(isinstance(items, list) and items and all(isinstance(i, str) and i.strip() for i in items),
            where, 'expected a nonempty list of strings')
    require(len(items) == len(set(items)), where, 'duplicate value')
    return set(items)


@cache
def source(path):
    return (ROOT / path).read_text(encoding='utf-8')


def commands(entry):
    if entry == 'view':
        dispatch = source('wallet/results.bend').split('def arity(', 1)[1].split('\ndef ', 1)[0]
        return set(re.findall(r'String\.eq\(command, "([a-z-]+)"\)', dispatch))
    text = source(entry + '.bend')
    if entry == 'connect':
        return set(re.findall(r'case (?:\[[^]]*\] |rest )?"([a-z]+)"', text))
    if entry == 'wallet':
        text += source('wallet/profile.bend')
    return set(re.findall(r'(?m)(?:^\s*case (?:_ <> |\[(?:_, )?|Con\{(?:_, Con\{)?)?|String\.eq\((?:cmd|kind), )"([a-z-]+)"', text))


def operations(chain, kind):
    if chain == 'bitcoin':
        watch = {'hardware': 'import-hardware', 'multisig': 'import-multisig'}.get(kind, 'import-btc')
        ops = {'watch': watch, 'receive': 'receive', 'sync': 'sync', 'prepare': 'prepare',
               'hardware-export': 'export-device', 'import-signed': 'combine' if kind == 'multisig' else 'import-signed',
               'preflight': 'preflight', 'submit': 'broadcast', 'status': 'status', 'replace': 'bump',
               'child-pays': 'cpfp', 'recover': 'restore', 'reconcile': 'reconcile'}
        if kind != 'hardware':
            ops['export'] = 'export-psbt'
        if kind == 'multisig':
            ops['cosigner-progress'] = 'cosigners'
        return ops
    prefix = PREFIX[chain]
    token = kind in ('erc20', 'spl')
    sync = prefix + '-sync'
    prepare = prefix + ('-token' if token else '') + '-prepare'
    ops = {'watch': prefix + '-token' if token else sync, 'sync': sync, 'prepare': prepare,
           'export': prepare, 'submit': prefix + '-submit', 'status': prefix + '-status', 'recover': sync}
    if prefix in ('sol', 'evm') and kind == 'native':
        ops['reconcile'] = 'reconcile'
    if prefix == 'sol':
        ops['preview'] = 'sol-preview'
        ops['nonce'] = 'sol-nonce'
        ops['release-nonce'] = 'sol-nonce-release'
        ops['saved-nonce'] = 'sol-nonce-show'
    if prefix == 'evm':
        if kind == 'erc20':
            ops['allowance'] = 'evm-allowance'
            ops['vault'] = 'evm-vault'
            ops['vault-prepare'] = 'evm-vault-prepare'
            ops['approve'] = 'evm-approve'
            ops['saved-allowances'] = 'evm-allowances'
            if chain == 'ethereum':
                ops['mainnet-swap-quote'] = 'evm-swap-quote'
                ops['mainnet-swap-prepare'] = 'evm-swap-prepare'
        ops['preview'] = 'evm-preview'
        ops['replace'] = 'evm-speed-up'
        ops['cancel'] = 'evm-cancel'
    if chain == 'base':
        ops.update(inspect='inspect', **{'import': 'import'})
    if chain == 'hyperevm' and kind == 'native':
        ops['deposit'] = 'hyper-deposit'
    return ops


@cache
def tests(path):
    module = ast.parse(source(path))
    return {f.name for c in module.body if isinstance(c, ast.ClassDef) for f in c.body
            if isinstance(f, ast.FunctionDef) and f.name.startswith('test_')} | {
        f.name for f in module.body if isinstance(f, ast.FunctionDef) and f.name in ('check', 'spend')}


def safety(mode, chain, kind, claims):
    # Only these pure decisions have proof coverage. IO and cryptography are outside their scope.
    if chain == 'bitcoin':
        review = 'btc/threshold-proof.bend:script_all' if kind == 'multisig' else 'btc/commitment-proof.bend:reviewed_input'
    else:
        family = 'hype' if chain == 'hypercore' else PREFIX[chain]
        action = 'token' if kind in ('erc20', 'spl') else kind
        review = f'{family}/policy-proof.bend:decided_{action}'
    levels = {'offline-review': 'proved', 'spending-policy': 'tested', 'local-signature': 'tested',
              'simulation': 'tested', 'settlement': 'tested', 'recovery': 'tested'}
    if kind == 'hardware':
        levels.update({'offline-review': 'assumed', 'spending-policy': 'none'})
    if kind in ('erc20', 'spl'):
        levels['recovery'] = 'none'
    if kind == 'spot':
        levels['simulation'] = 'none'
    proofs = {'offline-review': review}
    if kind == 'erc20':
        proofs.update({'vault-admission': 'evm/vault-proof.bend:exact',
                       'vault-classification': 'wallet/swap-settlement-proof.bend:exact',
                       'vault-difference': 'wallet/swap-settlement-proof.bend:difference',
                       'vault-review': 'evm/vault-review-proof.bend:reviewed',
                       'vault-budget': 'evm/vault-budget-proof.bend:vault_ceiling'})
        levels.update(dict.fromkeys(proofs, 'proved'))
        levels['vault-signature'] = 'tested'
        levels['vault-simulation'] = 'tested'
        levels['vault-settlement'] = 'tested'
    if mode == 'ethereum-erc20':
        proofs.update({'mainnet-swap-admission': 'evm/swap-proof.bend:exact',
                       'mainnet-swap-review': 'evm/swap-review-proof.bend:reviewed',
                       'mainnet-swap-classification': 'wallet/swap-settlement-proof.bend:exact',
                       'mainnet-swap-budget': 'evm/swap-budget-proof.bend:swap_ceiling'})
        levels.update(dict.fromkeys(proofs, 'proved'))
        levels['mainnet-swap-signature'] = 'tested'
        levels['mainnet-swap-simulation'] = 'tested'
        levels['mainnet-swap-settlement'] = 'tested'
    keys(claims, levels, mode + '.safety')
    for prop, expected in levels.items():
        where = mode + '.' + prop
        claim = claims[prop]
        keys(claim, ('level', 'evidence'), where)
        level, ref = claim['level'], claim['evidence']
        require(level == expected, where, f'expected {expected}, got {level}')
        require(isinstance(ref, str), where, 'expected evidence reference')
        path, _, name = ref.partition(':')
        if level == 'proved':
            require(ref == proofs[prop] and (ROOT / path).is_file() and
                    re.search(rf'^law {re.escape(name)}:', source(path), re.M), where, f'expected proof law: {ref}')
        elif level == 'tested':
            require(re.fullmatch(r'(?:test_\w+|\w+_check)\.py', path) and (ROOT / path).is_file() and
                    name in tests(path), where, f'unknown test: {ref}')
        else:
            require(path == 'VERIFICATION.md' and re.search(rf'^#+ {re.escape(name)}$', source(path), re.M),
                    where, f'unknown heading: {ref}')


def check(data):
    keys(data, ('version', 'interfaces', 'facts', 'modes'), 'inventory')
    require(type(data['version']) is int and data['version'] == 1, 'version', 'expected 1')
    facts = data['facts']
    keys(facts, ('simulated', 'signed', 'submitted', 'confirmed'), 'facts')
    for fact, meanings in facts.items():
        keys(meanings, CHAINS, fact)
    for chain in CHAINS:
        strings([f[chain] for f in facts.values()], 'facts.' + chain)

    interfaces = data['interfaces']
    keys(interfaces, ('agent', 'cli-wallet', 'cli-signer', 'cli-view', 'cli-connect'), 'interfaces')
    agent = interfaces['agent']
    keys(agent, ('asset', 'signs', 'readOnly', 'tools'), 'agent')
    require(agent['signs'] is False and agent['readOnly'] is False, 'agent', 'expected unsigned preparation only')
    require(strings(agent['tools'], 'agent') == {'profiles', 'balance', 'history', 'addresses', 'status',
                                                 'preview_payment', 'simulate_plan', 'prepare_payment'},
            'agent', 'unexpected tool set')
    targets = runpy.run_path(ROOT / 'release/build.py')['TARGETS']
    binaries = runpy.run_path(ROOT / 'release/verify.py')['BINARIES']
    require(set(targets) == set(binaries), 'release', 'build and verification targets differ')
    require(targets.get(agent['asset']) == 'mcp', 'agent', 'wrong release asset')
    guarded = {'validate-return', 'submit-plan'}
    for interface, entry in [('cli-wallet', 'wallet'), ('cli-signer', 'sigmoid'), ('cli-view', 'view'),
                             ('cli-connect', 'connect')]:
        item = interfaces[interface]
        keys(item, ['asset', 'signs', 'commands'] + (['limits'] if entry in ('wallet', 'view') else []), interface)
        require(item['signs'] is (interface == 'cli-signer'), interface, 'only cli-signer signs')
        require(isinstance(item['asset'], str) and targets.get(item['asset']) == entry, interface, 'wrong release asset')
        available = commands(entry)
        listed = strings(item['commands'], interface)
        require(listed <= available, interface, f'not dispatched: {listed - available}')
        require(guarded & listed == (guarded if entry == 'wallet' else set()), interface,
                'only cli-wallet can validate or submit a signed return')
        if entry in ('wallet', 'view'):
            strings(item['limits'], interface + '.limits')
        if entry == 'wallet':
            wallet, offered = available, listed
        elif entry == 'connect':
            require(listed == available == {'pair', 'approve', 'reject', 'list', 'listen', 'requests', 'prepare', 'answer', 'vote', 'refuse', 'resend', 'revoke'},
                    interface, 'wrong WalletConnect commands')
        elif entry == 'view':
            require(listed == available, interface, f'missing commands: {available - listed}')
        else:
            require(listed == {'create', 'typed', 'vote', 'address', 'policy', 'review', 'sign'}, interface, 'wrong signer commands')

    networks = set(re.findall(r'case "(\w+)" "(\w+)":', source('wallet/account.bend')))
    networks.update(re.findall(r'case \w+\{\}: Domain\{"(\w+):(\w+)"', source('evm/intent.bend')))
    rows = re.findall(r'^\| `(\w+)` \| ([^|]+) \|', source('README.md'), re.M)
    documented = {(cmd, network) for cmd, cell in rows for network in re.findall(r'`(\w+)`', cell)}
    modes = data['modes']
    keys(modes, [f'{chain}-{kind}' for chain in CHAINS for kind in KINDS[chain]], 'modes')
    used = guarded | {'units'}
    covered = set()
    for mode, item in modes.items():
        keys(item, ('chain', 'kind', 'networks', 'operations', 'safety', 'limits'), mode)
        chain, kind = mode.split('-')
        require((item['chain'], item['kind']) == (chain, kind), mode, 'wrong chain or kind')
        pairs = {(CHAINS[chain], n) for n in strings(item['networks'], mode + '.networks')}
        expected = {p for p in networks if p[0] == CHAINS[chain]}
        require(pairs == expected and pairs <= documented, mode, f'network mismatch: {(pairs ^ expected) | (pairs - documented)}')
        covered.update(pairs)
        ops = operations(chain, kind)
        keys(item['operations'], ops, mode + '.operations')
        for op, word in ops.items():
            require(item['operations'][op] == word and word in wallet, mode, f'{op} requires {word}')
        used.update(ops.values())
        safety(mode, chain, kind, item['safety'])
        strings(item['limits'], mode + '.limits')
    require(covered == networks, 'modes', f'uncovered network: {networks - covered}')
    require(used == offered, 'cli-wallet', f'command mismatch: {used ^ offered}')
    markers = {cmd for cmd in wallet if cmd.startswith('import-') or cmd.endswith('prepare')}
    require(markers <= used, 'modes', f'uncovered wallet commands: {markers - used}')


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / 'capabilities.json'
    check(json.loads(path.read_text(encoding='utf-8')))
    print('Checked backend capabilities and evidence')
