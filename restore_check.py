from pathlib import Path
import os
from broadcast_check import isolated
import sqlite3
import subprocess
import sys
import tempfile

from check import command
from test_btc import ROOT


def check(db, port, cookie):
    isolated(os.environ['SIGMOID_TEST_ROOT'], port, db, cookie)
    node = ['--network', 'regtest', '--port', port, '--cookie', cookie]
    for name, purpose, scan in [('wpkh', 84, 'sigmoid-scan'), ('tr', 86, 'sigmoid-tap')]:
        export = command(['btc', 'xpub', '--network', 'regtest', '--path', f"m/{purpose}'/1'/0'"])
        assert not export.returncode, export.stderr
        key, receive, change = export.stdout.decode().splitlines()
        with tempfile.TemporaryDirectory() as tmp:
            fresh = str(Path(tmp) / 'wallet.db')

            def run(path, cmd, *args, error=None):
                result = subprocess.run(['./sigmoid-wallet', '--db', path, cmd, name, *args],
                                        text=True, capture_output=True, timeout=120)
                if error:
                    assert result.returncode and error in result.stderr, result
                else:
                    assert not result.returncode, result
                    if cmd == 'receive':
                        assert not result.stderr, result
                return result.stdout

            run(db, 'sync', *node, scan, '0', '3')
            with sqlite3.connect(db) as conn:
                a, b = conn.execute('SELECT external,internal FROM cursors WHERE xpub=?', (key,)).fetchone()
            run(fresh, 'import-btc', *node, receive, change)
            args = [*node, 'restore-' + name, '0', '3']
            fp = ROOT.my_fingerprint.hex()
            run(fresh, 'restore', *args, '00000000', str(a), str(b), error='fingerprint mismatch')
            run(fresh, 'restore', *args, fp, '1000000', str(b), error='Incomplete history')
            run(fresh, 'restore', *node, 'not-loaded', '0', '3', fp, str(a), str(b), error='rejected')
            run(fresh, 'receive', *node, error='Incomplete recovery')
            result = run(fresh, 'restore', *args, fp, '0', '0')
            assert 'Local labels' in result
            with sqlite3.connect(fresh) as conn:
                restored = conn.execute('SELECT external,internal FROM cursors WHERE xpub=?', (key,)).fetchone()
                assert restored == (a, b), (restored, a, b)
                for desc, floor in ((receive, a), (change, b)):
                    scanned, used, complete = conn.execute(
                        'SELECT scanned,used_until,complete FROM scans WHERE desc=?', (desc,)).fetchone()
                    assert complete and scanned >= max(floor, used) + 3
            for cmd in ('balance', 'utxos', 'history'):
                assert run(db, cmd) == run(fresh, cmd), cmd
            with sqlite3.connect(db) as conn:
                txid, = conn.execute('SELECT txid FROM submissions WHERE plan=?', ('replacement-' + name,)).fetchone()
                kid, = conn.execute('SELECT txid FROM submissions WHERE plan=?', ('accelerate-' + name,)).fetchone()
            assert f'{kid}:0 ' in run(fresh, 'utxos')
            assert f'{txid}:1 ' in run(fresh, 'history') and f'spent by {kid}' in run(fresh, 'history')
            assert f'spent by {txid}' in run(fresh, 'history')
            if name == 'wpkh':
                assert run(fresh, 'history').count('spent by') >= 2
            for cmd in ('receive', 'change'):
                assert run(db, cmd, *node) == run(fresh, cmd, *node), cmd


if __name__ == '__main__':
    check(*sys.argv[1:])
