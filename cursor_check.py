from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sqlite3
import sys

from embit import descriptor, networks
from test_results import view
from test_wallet import wallet


def check_addresses(db, name, expected):
    before = Path(db).read_bytes()
    for _ in range(3):
        result = view('--db', db, 'addresses', name)
        assert result.returncode == 0, result
        assert json.loads(result.stdout)['result']['addresses'] == [
            {'index': str(i), 'address': expected[i]} for i in reversed(range(len(expected)))
        ], result
        assert Path(db).read_bytes() == before


def check(db, name, network, port, cookie, receive, change):
    node = ['--network', network, '--port', port, '--cookie', cookie]
    net = networks.NETWORKS['regtest' if network == 'regtest' else 'test']

    def issue(branch, profile=name, fail=False):
        result = wallet('--db', db, branch, profile, *node)
        if fail:
            assert result.returncode != 0 and not result.stdout, result
            return
        assert result.returncode == 0, result.stderr
        warning = f'Warning: The wallet has not checked {profile} for used addresses. Run discover first.\n'
        assert result.stderr == (warning.encode() if branch == 'receive' else b''), result
        return result.stdout.decode().strip()

    check_addresses(db, name, [])
    external = descriptor.Descriptor.from_string(receive)
    internal = descriptor.Descriptor.from_string(change)
    with ThreadPoolExecutor(4) as pool:
        addresses = list(pool.map(issue, ['receive'] * 4))
    assert set(addresses) == {external.derive(i).address(net) for i in range(4)}
    assert issue('change') == internal.derive(0).address(net)
    alias = name + '_alias'
    result = wallet('--db', db, 'import-btc', alias, *node, receive, change)
    assert result.returncode == 0, result.stderr
    assert issue('receive', alias) == external.derive(4).address(net)
    expected = [external.derive(i).address(net) for i in range(5)]
    check_addresses(db, name, expected)
    check_addresses(db, alias, expected)
    with sqlite3.connect(db) as conn:
        conn.execute("CREATE TRIGGER refuse BEFORE UPDATE ON cursors BEGIN SELECT RAISE(FAIL,'failed write'); END")
    issue('receive', fail=True)
    check_addresses(db, name, expected)
    with sqlite3.connect(db) as conn:
        conn.execute('DROP TRIGGER refuse')
    assert issue('receive') == external.derive(5).address(net)
    key = receive.split(']')[1].split('/')[0]
    with sqlite3.connect(db) as conn:
        conn.execute('UPDATE cursors SET external=2147483648 WHERE xpub=?', (key,))
    issue('receive', fail=True)
    assert issue('change') == internal.derive(1).address(net)
    with sqlite3.connect(db) as conn:
        conn.execute('UPDATE cursors SET external=6 WHERE xpub=?', (key,))
    device = name + '_device'
    hardware = ['--db', db, 'import-hardware', device, *node, receive, change]
    for wrong in (external.derive(1).address(net), internal.derive(0).address(net)):
        result = wallet(*hardware, wrong)
        assert result.returncode == 1 and b'does not match' in result.stderr, result
    with sqlite3.connect(db) as conn:
        assert not conn.execute('SELECT 1 FROM profiles WHERE name=?', (device,)).fetchall()
    result = wallet(*hardware, external.derive(0).address(net))
    assert result.returncode == 0, result.stderr
    with sqlite3.connect(db) as conn:
        assert conn.execute('SELECT receive,change FROM descriptors WHERE name=?', (device,)).fetchone() == (receive, change)


if __name__ == '__main__':
    check(*sys.argv[1:])
