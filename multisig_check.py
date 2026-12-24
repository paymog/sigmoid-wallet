import json
import os
import sqlite3
import subprocess
import sys

from embit import bip32, descriptor, networks
from embit.descriptor.checksum import add_checksum
from cursor_check import check_addresses
from test_wallet import wallet


def cosigners(coin, version):
    keys = []
    for seed in (1, 2, 3):
        root = bip32.HDKey.from_seed(bytes([seed]) * 32)
        account = root.derive(f'm/48h/{coin}h/0h/2h').to_public().to_base58(version)
        keys.append(f"[{root.my_fingerprint.hex()}/48'/{coin}'/0'/2']{account}")
    return keys


def pair(keys, threshold=2):
    return [add_checksum(f'wsh(sortedmulti({threshold},' + ','.join(f'{key}/{branch}/*' for key in keys) + '))')
            for branch in (0, 1)]


def check(db, network, port, cookie):
    node = ['--network', network, '--port', port, '--cookie', cookie]
    net = networks.NETWORKS['regtest' if network == 'regtest' else 'test']
    cli = [os.path.join(os.getenv('CORE_BIN', ''), 'bitcoin-cli'), f'-{network}', '-conf=/dev/null',
           f'-rpcport={port}', f'-rpccookiefile={cookie}']
    keys = cosigners(1, net['xpub'])
    first = None
    for name, order in [('multi', (0, 1, 2)), ('multi_b', (2, 0, 1))]:
        receive, change = pair([keys[i] for i in order])
        result = wallet('--db', db, 'import-multisig', name, *node, receive, change)
        assert result.returncode == 0, result.stderr
        for text in (receive, change):
            parsed = descriptor.Descriptor.from_string(text)
            for index in (0, 5):
                core = json.loads(subprocess.check_output([*cli, 'deriveaddresses', text, f'[{index},{index}]']))
                assert core == [parsed.derive(index).address(net)]
        with sqlite3.connect(db) as conn:
            address, = conn.execute('SELECT address FROM profiles WHERE name=?', (name,)).fetchone()
            assert conn.execute('SELECT receive,change FROM descriptors WHERE name=?', (name,)).fetchone() == (receive, change)
        assert address == descriptor.Descriptor.from_string(receive).derive(0).address(net)
        assert first in (None, address)
        first = address

    def run(*args):
        result = subprocess.run(['./sigmoid-wallet', '--db', db, *args], capture_output=True, timeout=180)
        assert result.returncode == 0, result
        return result.stdout.decode().strip()

    # The same keys with another threshold are a different signer policy.
    other = pair(keys, 3)
    run('import-multisig', 'multi_other', *node, *other)
    external, internal = (descriptor.Descriptor.from_string(text) for text in pair(keys))

    def at(branch, index):
        return branch.derive(index).address(net)
    assert run('receive', 'multi', *node) == at(external, 0)
    assert run('receive', 'multi_b', *node) == at(external, 1)
    assert run('change', 'multi_b', *node) == at(internal, 0)
    separate = run('receive', 'multi_other', *node)
    assert separate == at(descriptor.Descriptor.from_string(other[0]), 0)
    check_addresses(db, 'multi_other', [separate])
    check_addresses(db, 'multi', [at(external, i) for i in range(2)])
    assert run('receive', 'multi', *node) == at(external, 2)
    check_addresses(db, 'multi_b', [at(external, i) for i in range(3)])

    for address in (at(external, 1), at(internal, 0)):
        subprocess.check_call([*cli, '-rpcclienttimeout=180', 'generatetoaddress', '1', address, '2000000000'],
                              stdout=subprocess.DEVNULL)
    paid = {(at(external, 1), 5_000_000_000), (at(internal, 0), 5_000_000_000)}
    for name, expected in [('multi', paid), ('multi_b', paid), ('multi_other', set())]:
        core = 'sigmoid-' + name
        subprocess.check_call([*cli, '-named', 'createwallet', f'wallet_name={core}', 'disable_private_keys=true', 'blank=true'],
                              stdout=subprocess.DEVNULL)
        run('sync', name, *node, core, '0', '3')
        with sqlite3.connect(db) as conn:
            rows = conn.execute('SELECT address,sats FROM ledger WHERE name=?', (name,)).fetchall()
        assert len(rows) == len(expected) and set(rows) == expected, (name, rows)
    assert run('receive', 'multi', *node) == at(external, 3)
    assert run('change', 'multi', *node) == at(internal, 1)


def spend(db, network, port, cookie, address):
    from embit import psbt, script
    # Seeds 1 and 2 hold two of the three cosigner keys.
    node = ['--network', network, '--port', port, '--cookie', cookie]
    net = networks.NETWORKS['regtest']
    cli = [os.path.join(os.getenv('CORE_BIN', ''), 'bitcoin-cli'), f'-{network}', '-conf=/dev/null',
           f'-rpcport={port}', f'-rpccookiefile={cookie}', 'getrawmempool']
    external, internal = (descriptor.Descriptor.from_string(text) for text in pair(cosigners(1, net['xpub'])))

    def run(*args):
        result = subprocess.run(['./sigmoid-wallet', '--db', db, *args], capture_output=True, timeout=180)
        assert result.returncode == 0, result
        return result.stdout.decode().strip()

    run('sync', 'multi', *node, 'sigmoid-multi', '0', '3')
    payment = psbt.PSBT.from_base64(run('prepare', 'multi', *node, 'multi-pay', '--rate', '2', '2000', address, '0.1'))
    scope, = payment.inputs
    assert scope.witness_script in (external.derive(1).witness_script(), internal.derive(0).witness_script())
    assert len(scope.bip32_derivations) == 3 and scope.non_witness_utxo.txid() == payment.tx.vin[0].txid
    paid, kept = payment.tx.vout
    assert (paid.value, paid.script_pubkey) == (10_000_000, script.address_to_scriptpubkey(address))
    assert kept.script_pubkey == internal.derive(2).script_pubkey()
    assert payment.outputs[1].witness_script == internal.derive(2).witness_script()
    assert len(payment.outputs[1].bip32_derivations) == 3
    assert 0 < payment.fee() <= 2000 and scope.utxo.value == paid.value + kept.value + payment.fee()
    assert psbt.PSBT.from_base64(run('export-device', 'multi-pay')).serialize() == payment.serialize()
    refused = subprocess.run(['./sigmoid-wallet', '--db', db, 'prepare', 'multi_other', *node, 'other-pay', '--rate', '2', '2000', address, '0.1'],
                             capture_output=True, timeout=180)
    assert refused.returncode and not refused.stdout, refused

    def partial(seed, base=payment):
        reply = psbt.PSBT.from_base64(base.to_base64())
        assert reply.sign_with(bip32.HDKey.from_seed(bytes([seed]) * 32)) == 1
        return reply

    def wallet_stdin(command_name, data, *extra, plan='multi-pay'):
        return subprocess.run(['./sigmoid-wallet', '--db', db, command_name, plan, *extra], input=data, capture_output=True, timeout=180)

    def send(plan, base):
        merged = wallet_stdin('combine', '\n'.join(partial(seed, base).to_base64() for seed in (1, 2)).encode(), plan=plan)
        assert not merged.returncode, merged
        checked = wallet_stdin('preflight', merged.stdout, *node, plan=plan)
        assert not checked.returncode, checked
        sent = wallet_stdin('broadcast', checked.stdout, *node, plan=plan)
        assert not sent.returncode, sent
        return sent.stdout.decode().strip()

    def combine(*parts):
        return wallet_stdin('combine', '\n'.join(part.to_base64() for part in parts).encode())
    first, second = partial(1), partial(2)
    clash = partial(1)
    key, = clash.inputs[0].partial_sigs
    signature = clash.inputs[0].partial_sigs[key]
    clash.inputs[0].partial_sigs[key] = signature[:-2] + bytes([signature[-2] ^ 1]) + signature[-1:]
    for parts in [(first,), (first, first), (first, clash), (first, second, clash), (clash, second)]:
        refused = combine(*parts)
        assert refused.returncode and not refused.stdout, refused
    forged = partial(2)
    forged.inputs[0].partial_sigs[key] = clash.inputs[0].partial_sigs[key]
    assert wallet_stdin('preflight', forged.to_base64().encode(), *node).returncode
    orders = [combine(first, second), combine(second, first)]
    raws = []
    for merged in orders:
        assert not merged.returncode, merged
        checked = wallet_stdin('preflight', merged.stdout, *node)
        assert not checked.returncode, checked
        raws.append(checked.stdout)
    assert raws[0] == raws[1]
    sent = wallet_stdin('broadcast', raws[0], *node)
    assert not sent.returncode, sent
    txid = sent.stdout.decode().strip()
    assert txid == payment.tx.txid().hex()

    run('sync', 'multi', *node, 'sigmoid-multi', '0', '3')
    # The increase covers a single-key witness but not the multisig one.
    low = subprocess.run(['./sigmoid-wallet', '--db', db, 'bump', 'multi-pay', *node, 'multi-low', str(payment.fee() + 170), '1000'], capture_output=True, timeout=180)
    assert low.returncode and b'below relay minimum' in low.stderr and not low.stdout, low
    replacement = psbt.PSBT.from_base64(run('bump', 'multi-pay', *node, 'multi-bump', '1000', '1000'))
    assert replacement.fee() == 1000 and replacement.tx.vout[0].serialize() == paid.serialize()
    assert replacement.tx.vout[1].script_pubkey == kept.script_pubkey and replacement.tx.vout[1].value == kept.value + payment.fee() - 1000
    assert replacement.inputs[0].witness_script == scope.witness_script and len(replacement.outputs[1].bip32_derivations) == 3
    bumped = send('multi-bump', replacement)
    assert bumped == replacement.tx.txid().hex() != txid
    mempool = subprocess.check_output(cli).decode()
    assert bumped in mempool and txid not in mempool

    run('sync', 'multi', *node, 'sigmoid-multi', '0', '3')
    child = psbt.PSBT.from_base64(run('cpfp', 'multi-bump', *node, 'multi-child', '1', '2000', '3000'))
    assert child.fee() == 2000 and (child.tx.vin[0].txid.hex(), child.tx.vin[0].vout) == (bumped, 1)
    assert child.tx.vout[0].script_pubkey == internal.derive(3).script_pubkey()
    assert child.inputs[0].witness_script == internal.derive(2).witness_script()
    assert child.outputs[0].witness_script == internal.derive(3).witness_script() and len(child.outputs[0].bip32_derivations) == 3
    kid = send('multi-child', child)
    entry = json.loads(subprocess.check_output([*cli[:-1], 'getmempoolentry', kid]))
    assert round(entry['fees']['ancestor'] * 100_000_000) == 3000, entry

    block, = json.loads(subprocess.check_output([*cli[:-1], '-rpcclienttimeout=180', 'generatetoaddress', '1', address, '2000000000']))
    assert {bumped, kid} <= set(json.loads(subprocess.check_output([*cli[:-1], 'getblock', block]))['tx'])
    spent = json.loads(subprocess.check_output([*cli[:-1], 'gettxout', bumped, '0']))
    assert spent['confirmations'] == 1 and round(spent['value'] * 100_000_000) == 10_000_000, spent
    assert subprocess.check_output(cli).decode().strip() == '[\n]'


if __name__ == '__main__':
    if sys.argv[1] == 'spend':
        spend(*sys.argv[2:])
    else:
        check(*sys.argv[1:])
