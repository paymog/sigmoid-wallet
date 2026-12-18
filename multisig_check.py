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


if __name__ == '__main__':
    check(*sys.argv[1:])
