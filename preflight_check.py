import json
import os
import sqlite3
import subprocess
import sys

from embit import psbt
from check import invoke
from test_btc import fixture


def check(db, port, cookie, address):
    node = ['--network', 'regtest', '--port', port, '--cookie', cookie]
    wallet = ['./sigmoid-wallet', '--db', db]
    cli = [os.path.join(os.getenv('CORE_BIN', ''), 'bitcoin-cli'), '-regtest', '-conf=/dev/null',
           f'-rpcport={port}', f'-rpccookiefile={cookie}']
    before = subprocess.check_output([*cli, 'getrawmempool'])

    def preflight(name, data, error=None):
        result = subprocess.run([*wallet, 'preflight', name, *node], input=data, capture_output=True, timeout=20)
        if error:
            assert result.returncode and not result.stdout and error in result.stderr, result
        else:
            assert not result.returncode, result.stderr
            return result.stdout.strip().decode()

    def sign(unsigned):
        result = invoke(['btc', 'sign', '--network', 'regtest'], unsigned)
        assert not result.returncode, result.stderr
        return result.stdout

    subprocess.check_call([*wallet, 'sync', 'tr', *node, 'sigmoid-tap', '0', '3'], timeout=90)
    for profile in ('wpkh', 'tr'):
        name = 'check-' + profile
        unsigned = subprocess.check_output([*wallet, 'prepare', profile, *node, name, '--rate', '2', '1000', address, '0.0001'])
        preflight(name, unsigned, b'Incomplete signatures')
        signed = sign(unsigned)
        changed = psbt.PSBT.from_base64(signed.decode().strip())
        changed.outputs[0].value += 1
        preflight(name, changed.to_base64().encode(), b'differs')
        with sqlite3.connect(db) as conn:
            conn.execute("UPDATE plans SET cap='1' WHERE id=?", (name,))
        preflight(name, signed, b'Fee exceeds')
        with sqlite3.connect(db) as conn:
            conn.execute("UPDATE plans SET cap='1000' WHERE id=?", (name,))
        imported = subprocess.run([*wallet, 'import-signed', name], input=signed, capture_output=True, timeout=20)
        assert not imported.returncode and imported.stdout.strip() == signed.strip(), imported
        forged = psbt.PSBT.from_base64(signed.decode().strip())
        scope = forged.inputs[0]
        if scope.partial_sigs:
            key, = scope.partial_sigs
            body = bytearray(scope.partial_sigs[key])
            body[-2] ^= 1
            scope.partial_sigs[key] = bytes(body)
        else:
            body = bytearray(scope.unknown[b'\x13'])
            body[-1] ^= 1
            scope.unknown = {**scope.unknown, b'\x13': bytes(body)}
        result = subprocess.run([*wallet, 'preflight', name, *node], input=forged.to_base64().encode(), capture_output=True, timeout=20)
        assert result.returncode and not result.stdout, result
        offline = subprocess.run([*wallet, 'import-signed', name], input=forged.to_base64().encode(), capture_output=True, timeout=20)
        assert offline.returncode and not offline.stdout and b'does not verify' in offline.stderr, offline
        raw = preflight(name, signed)
        expected = json.loads(subprocess.check_output([*cli, '-stdin', 'finalizepsbt'], input=signed))
        assert raw == expected['hex']
        subprocess.check_call([*wallet, 'abandon', name])

    mixed, _ = fixture(1)
    with sqlite3.connect(db) as conn:
        conn.execute("INSERT INTO plans(id,name,network,tip,recipients,rate,cap,psbt,state) VALUES('mixed','wpkh','regtest','synthetic','','1','1000',?,'prepared')", (mixed.to_base64(),))
    signed = sign(mixed.to_base64().encode())
    preflight('mixed', signed, b'Mempool rejected')
    mixed.inputs.reverse()
    preflight('mixed', mixed.to_base64().encode(), b'differs')
    assert subprocess.check_output([*cli, 'getrawmempool']) == before


if __name__ == '__main__':
    check(*sys.argv[1:])
