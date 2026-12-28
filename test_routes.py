import base64
import json
import os
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import patch

from embit import bip32, networks, psbt, script
from eth_account import Account
import rlp
from solders.transaction import Transaction

from check import command
from multisig_check import pair
import test_btc as btc
import test_eth as eth
import test_hype as hype
from test_profiles import ETH, PATH
import test_sol as sol
import test_spl as spl


# Include the wrappers: calling an approved helper from a new command is also a bypass.
SITES = {
    'keys:for_sign': ['btc/cli:authorize', 'evm/cli:transfer.signer', 'evm/vote-cli:prepare', 'sol/cli:review.request'],
    'keys:unlock': ['btc/cli:authorize', 'evm/transaction:sign_approved', 'evm/vote-cli:sign',
                    'hype/spot:sign_parts', 'sol/cli:sign'],
    'keys:recoverable': ['evm/transaction:sign_approved', 'evm/vote-cli:sign', 'hype/spot:sign_parts'],
    'evm/vote-cli:sign': ['evm/vote-cli:prepare'],
    'keys:edsign': ['sol/cli:sign'],
    'keys:apply': ['keys:point', 'keys:recoverable', 'keys:edpub', 'keys:edsign'],
    'keys:wallet.words': ['keys:apply'],
    'btc/sign:send': ['btc/cli:authorize'],
    'btc/sign:sign.inputs': ['btc/sign:send', 'btc/sign:sign.inputs'],
    'btc/sign:sign.job': ['btc/sign:sign.inputs'],
    'btc/sign:ecdsa': ['btc/sign:sign.job'],
    'btc/sign:tap.sign': ['btc/sign:sign.job'],
    'btc/sign:tap.bytes': ['btc/sign:tap.sign'],
    'btc/sign:schnorr': ['btc/sign:tap.bytes'],
    'ecdsa.sign.words': ['btc/sign:ecdsa'],
    'schnorr.sign.words': ['btc/sign:schnorr', 'spend/attest:sign'],
    'spend/attest:sign': ['spend/attest:attest'],
    'spend/attest:attest': ['spend/cli:command'],
    'evm/transaction:sign_approved': ['evm/transaction:approve'],
    'evm/transaction:approve': ['evm/transaction:sign', 'evm/transaction:token', 'evm/transaction:grant',
                                'evm/transaction:vault', 'evm/transaction:swap'],
    'sol/cli:sign': ['sol/cli:approve'],
    'hype/spot:sign_parts': ['hype/spot:sign'],
    'approval:authorize': ['btc/cli:authorize', 'evm/transaction:approve', 'evm/vote-cli:prepare',
                           'sol/cli:approve', 'hype/spot:authorize'],
}


def signer_sources():
    pending = {'sigmoid'}
    seen = set()
    while pending:
        module = pending.pop()
        seen.add(module)
        text = Path(module + '.bend').read_text()
        aliases = {}
        for path, alias in re.findall(r'^import (\.\S+)\.bend as (\w+)', text, re.M):
            aliases[alias] = os.path.normpath(Path(module).parent / path)
        pending.update(set(aliases.values()) - seen)
        yield module, aliases, text


class Guard(unittest.TestCase):
    def test_signing_sites(self):
        sites = []
        for module, aliases, text in signer_sources():
            for name, body in re.findall(r'^def ([\w.]+)\((.*?)(?=^\S|\Z)', text, re.M | re.S):
                caller = f'{module}:{name}'
                code = re.sub(r'"(?:\\.|[^"\\])*"|#[^\n]*', '', body)
                for symbol in re.findall(r'\b\w+(?:\.\w+)*', code):
                    prefix, _, member = symbol.partition('.')
                    target = f'{aliases[prefix]}:{member}' if prefix in aliases else f'{module}:{symbol}'
                    if member.endswith('.sign.words'):
                        target = member
                    if target in SITES or target.endswith('.sign.words'):
                        sites.append(f'{caller} -> {target}')
                if caller in SITES['approval:authorize']:
                    callback = {
                        'btc/cli:authorize': 'u => IO.bind(Bip.Ext, Unit, Keys.unlock(Bip.Ext, signing), key => Sign.send(p, jobs, key))',
                        'evm/transaction:approve': '_ => sign_approved(key, preimage, signed(plan))',
                        'evm/vote-cli:prepare': '_ => sign(locked, s, doc)',
                        'sol/cli:approve': 'u => sign(secret, preimage)',
                        'hype/spot:authorize': 'send',
                    }[caller]
                    self.assertRegex(body.strip(), r'Approval\.authorize\([^\n]*, ' + re.escape(callback) + r'\)$')
                if caller == 'hype/spot:sign':
                    self.assertIn('a => facts => send => authorize(mode, a, signer, text, own, facts, send),\n'
                                  '      parts => next => sign_parts(key, parts, next)', body)
                if caller == 'hype/policy:route':
                    self.assertIn('gate(a)(facts)(_ => I.exchange(T, a, parts, provider, emit))', body)
                if module == 'keys' and name in ('point', 'edpub'):
                    self.assertIn('apply(' + ('0' if name == 'point' else '2') + ',', body)
        self.assertCountEqual(sites, [f'{caller} -> {target}' for target, callers in SITES.items() for caller in callers])


def bitcoin(tmp):
    roots = [btc.ROOT, bip32.HDKey.from_seed(b'\x02' * 32), bip32.HDKey.from_seed(b'\x03' * 32)]
    keys, _, _, record, build = btc.multisig_plan(tmp, roots)
    multi = psbt.PSBT.from_base64(build('380', record).stdout.decode().strip())
    for net, args, tx in [('regtest', [], btc.fixture(1)[0]),
                          ('regtest', ['--account', btc.account(pair(keys)[0])], multi),
                          ('mainnet', [], btc.fixture()[0]), ('signet', [], btc.fixture(1)[0])]:
        dest = tx.outputs[0].script_pubkey.address(networks.NETWORKS[net if net == 'regtest' else 'main' if net == 'mainnet' else 'test'])
        data = tx.to_base64().encode()
        tx.outputs[0].script_pubkey = script.p2wpkh(roots[1].get_public_key())
        yield ['btc', 'sign', '--network', net, *args], btc.ROOT.sec().hex(), 'btc:' + net, dest, data, tx.to_base64().encode()


def accounts():
    for args, chain in [(eth.SEPOLIA, 11155111), (eth.HYPEREVM, 998), (eth.ETH_MAINNET, 1), (eth.HYPEREVM_MAINNET, 999),
                        (['base', 'sign', '--network', 'mainnet'], 8453), (['base', 'sign', '--network', 'sepolia'], 84532)]:
        for token in (False, True):
            contract = bytes.fromhex('cd' * 20)
            family = 'base' if args[0] == 'base' else 'evm'
            asset = f'{family}:{chain}:' + ('erc20:' + contract.hex() if token else 'native')

            def packet(to):
                data = bytes.fromhex('a9059cbb') + bytes(12) + to + (1).to_bytes(32) if token else b''
                fields = [chain, 1, 2, 3, 80000, contract if token else to, 0 if token else 1, data, []]
                return (b'erc20:' if token else b'') + b'0x02' + rlp.encode(fields).hex().encode()

            yield args, ETH, asset, '0x' + eth.TO.hex(), packet(eth.TO), packet(b'\x34' * 20)
    for args, action in [(hype.SIGN, hype.ACTION), (hype.MAINNET, hype.MAINNET_ACTION)]:
        asset = f'hype:{args[3]}:spot:' + action['token'][7:]
        other = dict(action, destination='0x' + eth.TO.hex())
        yield args, ETH, asset, action['destination'], json.dumps(action).encode(), json.dumps(other).encode()
    for net in ('devnet', 'mainnet'):
        args = ['sol', 'sign', '--network', net, '--blockhash']
        msg = sol.repeated()
        yield ([*args, sol.BLOCKHASH], sol.PAYER.decode(), f'sol:{net}:native', sol.BLOCKHASH,
               base64.b64encode(sol.UNSIGNED + msg), base64.b64encode(sol.UNSIGNED + sol.MESSAGE))
        yield ([*args, str(spl.BLOCK)], sol.PAYER.decode(), f'sol:{net}:spl:{spl.MINT}', str(spl.OWNER),
               spl.packet(), spl.packet(owner=spl.Pubkey.from_bytes(bytes([33]) * 32)))


class Routes(unittest.TestCase):
    def setUp(self):
        self.home = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.dict(os.environ, SIGMOID_HOME=str(self.home)))

    def ok(self, result):
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip()

    def refused(self, result, reason):
        self.assertNotEqual(result.returncode, 0, result.stderr)
        self.assertIn(reason, result.stderr)
        self.assertEqual(result.stdout, b'')

    def enroll(self, signer, asset, recipient, cap=2**256 - 1):
        net = ':'.join(asset.split(':')[:2])
        rules = (f'version 1\nnetwork {net}\nsigner {signer}\nfee {cap}\ncurrency -\n'
                 'fiat-payment -\nfiat-fee -\napprover -\n')
        assets = {asset}
        if ':erc20:' in asset or ':spl:' in asset:
            assets.add(net + ':native')
        for name in sorted(assets):
            rules += (f'asset {name}\naction transfer\nrecipients {recipient}\n'
                      f'payment {cap}\ndaily {cap}\nsecond -\n')
        path = self.home / 'input'
        path.write_text(rules)
        self.ok(command(['policy', 'enroll', str(path), '--replace']))

    def review(self, args, data):
        return command([args[0], 'review', *args[2:]], data)

    def test_routes(self):
        for args, signer, asset, recipient, data, denied in [*bitcoin(self.home), *accounts()]:
            with self.subTest(asset=asset, args=args):
                os.environ['SIGMOID_HOME'] = str(self.home / '-'.join(asset.split(':')[:2]))
                self.enroll(signer, asset, recipient)
                code = self.ok(self.review(args, data)).decode()
                sign = [*args, '--approve', code]
                signed = self.ok(command(sign, data))
                if asset.startswith('btc:'):
                    self.assertTrue(psbt.PSBT.from_base64(signed.decode()).inputs[0].partial_sigs)
                elif asset.startswith('sol:'):
                    Transaction.from_bytes(base64.b64decode(signed)).verify()
                elif asset.startswith(('evm:', 'base:')):
                    self.assertEqual(Account.recover_transaction(signed.decode()), signer)
                else:
                    self.assertIn('r', json.loads(signed)['signature'])
                self.refused(self.review(args, denied), b'recipient not allowed')
                self.refused(command(sign, denied), b'Approval mismatch')

    def test_networks(self):
        routes = [*bitcoin(self.home), *accounts()]
        for signer, asset in sorted({(s, a) for _, s, a, *_ in routes if ':erc20:' not in a and ':spl:' not in a}):
            os.environ['SIGMOID_HOME'] = str(self.home / asset)
            self.enroll(signer, asset, 'any')
            for args, key, other, _, data, _ in routes:
                if key != signer or other.split(':')[:2] == asset.split(':')[:2]:
                    continue
                with self.subTest(enrolled=asset, request=other, args=args):
                    if signer == ETH:
                        args = [*args, '--path', PATH]
                    self.refused(self.review(args, data), b'wrong network')

    def test_shared_network_bypass(self):
        single, _, _, signet = bitcoin(self.home)
        dev, main = [r for r in accounts() if r[2].startswith('sol:') and r[2].endswith(':native')]
        for restricted, alternate in [(main, dev), (signet, single)]:
            args, signer, asset, dest, _, denied = restricted
            other, _, other_asset, *_ = alternate
            with self.subTest(asset=asset):
                with patch.dict(os.environ, SIGMOID_HOME=str(self.home / 'alternate')):
                    self.enroll(signer, other_asset, 'any')
                    code = self.ok(self.review(other, denied)).decode()
                    permissive = (self.home / 'input').read_bytes()
                self.enroll(signer, asset, dest)
                self.refused(self.review(args, denied), b'recipient not allowed')
                self.refused(self.review(other, denied), b'wrong network')
                self.refused(command([*other, '--approve', code], denied), b'wrong network')
                directory = self.home / 'policy' / signer
                filename = '-'.join(other_asset.split(':')[:2]) + '.rules'
                (directory / filename).write_bytes(permissive)
                for route in [args, other]:
                    self.refused(self.review(route, denied), b'Conflicting spending policies')
                    self.refused(command([*route, '--approve', code], denied), b'Conflicting spending policies')
                self.assertEqual((self.home / 'usage' / (signer + '.log')).read_bytes(), b'')

    def test_signer_spelling(self):
        args, signer, asset, dest, data, _ = next(r for r in accounts() if r[0] == eth.ETH_MAINNET)
        code = self.ok(self.review(args, data)).decode()
        sign = [*args, '--approve', code]
        self.assertEqual(Account.recover_transaction(self.ok(command(sign, data)).decode()), signer)
        with patch.dict(os.environ, SIGMOID_HOME=str(self.home / 'lower')):
            self.enroll(signer.lower(), asset, dest)
            reason = ('Enroll under ' + signer).encode()
            self.refused(self.review(args, data), reason)
            self.refused(command(sign, data), reason)
        self.enroll(signer, asset, dest)
        code = self.ok(self.review(args, data)).decode()
        signed = self.ok(command([*args, '--approve', code], data))
        self.assertEqual(Account.recover_transaction(signed.decode()), signer)

    def test_bitcoin_commands(self):
        single, multi, *_ = bitcoin(self.home)
        self.enroll(single[1], single[2], 'any')
        for source, target in [(single, multi), (multi, single)]:
            code = self.ok(self.review(source[0], source[4])).decode()
            self.refused(command([*target[0], '--approve', code], target[4]), b'Approval mismatch')

    def test_state_and_path(self):
        args, signer, asset, dest, data, _ = next(accounts())
        self.enroll(signer, asset, dest)
        code = self.ok(self.review(args, data)).decode()
        self.refused(command([*args, '--path', "m/44'/60'/0'/0/1", '--approve', code], data), b'Approval mismatch')
        self.enroll(signer, asset, dest, 1000000)
        self.refused(command([*args, '--approve', code], data), b'Approval mismatch')
        sign = [*args, '--path', PATH, '--approve', self.ok(self.review(args, data)).decode()]
        log = self.home / 'usage' / (signer + '.log')
        lock = log.with_suffix('.log.lock')
        lock.touch()
        self.refused(command(sign, data), b'usage lock')
        lock.unlink()
        log.write_text('corrupt')
        self.refused(command(sign, data), b'invalid usage ledger')
        log.unlink()
        self.refused(command(sign, data), b'missing or invalid usage ledger')
        self.assertFalse(log.exists())
