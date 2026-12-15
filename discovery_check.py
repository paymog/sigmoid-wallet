import sqlite3
import subprocess
import sys


def scan(db, port, cookie):
    args = ['./sigmoid-wallet', '--db', db, 'discover', 'wpkh', '--network', 'regtest',
            '--port', port, '--cookie', cookie, 'sigmoid-scan', '0', '3']

    def discover():
        return subprocess.run(args, capture_output=True, text=True, timeout=60)

    first = discover()
    assert first.returncode == 0, first.stderr
    assert first.stdout.splitlines()[:2] == ['Used receive indices: 0,2', 'Used change indices: 2'], first.stdout
    with sqlite3.connect(db) as conn:
        conn.execute("CREATE TRIGGER interrupt BEFORE UPDATE OF scanned ON scans WHEN new.scanned > 3 BEGIN SELECT RAISE(FAIL,'interrupted'); END")
    failed = discover()
    assert failed.returncode and not failed.stdout and 'interrupted' in failed.stderr, failed
    with sqlite3.connect(db) as conn:
        conn.execute('DROP TRIGGER interrupt')
        assert conn.execute('SELECT scanned FROM scans WHERE complete=0').fetchall() == [(3,)]
        conn.execute("CREATE TRIGGER replay BEFORE UPDATE OF scanned ON scans WHEN old.complete=0 AND old.scanned=3 AND new.scanned<=3 BEGIN SELECT RAISE(FAIL,'replayed'); END")
    resumed = discover()
    assert resumed.returncode == 0, resumed.stderr
    assert resumed.stdout == first.stdout
    with sqlite3.connect(db) as conn:
        conn.execute('DROP TRIGGER replay')


if __name__ == '__main__':
    scan(*sys.argv[1:])
