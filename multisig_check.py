import json
import os
import sqlite3
import subprocess
import sys

from embit import bip32, descriptor, networks
from embit.descriptor.checksum import add_checksum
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
    assert run('receive', 'multi_other', *node) == at(descriptor.Descriptor.from_string(other[0]), 0)
    assert run('receive', 'multi', *node) == at(external, 2)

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
    node = ['--network', network, '--port', port, '--cookie', cookie]
    net = networks.NETWORKS['regtest']
    cli = [os.path.join(os.getenv('CORE_BIN', ''), 'bitcoin-cli'), f'-{network}', '-conf=/dev/null',
           f'-rpcport={port}', f'-rpccookiefile={cookie}', 'getrawmempool']
    before = subprocess.check_output(cli)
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
    refused = subprocess.run(['./sigmoid-wallet', '--db', db, 'prepare', 'multi_other', *node, 'other-pay', '--rate', '2', '2000', address, '0.1'],
                             capture_output=True, timeout=180)
    assert refused.returncode and not refused.stdout, refused
    run('abandon', 'multi-pay')
    assert subprocess.check_output(cli) == before


if __name__ == '__main__':
    if sys.argv[1] == 'spend':
        spend(*sys.argv[2:])
    else:
        check(*sys.argv[1:])
