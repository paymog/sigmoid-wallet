from decimal import Decimal
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import time


def check(db, port, cookie, pending, next_change):
    node = ['--network', 'regtest', '--port', port, '--cookie', cookie]

    def wallet(command, *args):
        return subprocess.check_output(['./sigmoid-wallet', '--db', db, command, 'wpkh', *args],
                                       text=True, timeout=60).strip()

    def rpc(*args, account='sigmoid-scan'):
        cli = Path(os.getenv('CORE_BIN', '')) / 'bitcoin-cli'
        result = subprocess.check_output([str(cli), '-regtest', '-conf=/dev/null', f'-rpcport={port}',
                                          f'-rpccookiefile={cookie}', f'-rpcwallet={account}', *args])
        return json.loads(result, parse_float=Decimal) if result.strip() else None

    def saved():
        return json.loads(subprocess.check_output(
            ['./sigmoid-view', '--db', db, 'balance', 'wpkh'], timeout=5))['result']

    def refresh():
        start = int(time.time())
        wallet('sync', *node, 'sigmoid-scan', '0', '3')
        end = int(time.time())
        snapshot = saved()
        assert start <= int(snapshot['refreshed_at']) <= end, snapshot
        return snapshot

    first = refresh()
    balance = wallet('balance')
    coins = wallet('utxos')
    history = wallet('history')
    confirmed = rpc('listunspent', '1')
    assert len(confirmed) == 1, confirmed
    change = confirmed[0]
    sats = int(change['amount'] * 100000000)
    assert balance.splitlines()[1] == f'Spendable: {sats} sat', balance
    assert f"{change['txid']}:{change['vout']} {sats} sat {change['address']} confirmed" in coins, coins
    assert f"spent by {change['txid']}" in history and 'spent by' not in coins, history
    immature = int(rpc('getbalances')['mine']['immature'] * 100000000)
    assert f'{immature} sat' in coins and 'immature' in coins, coins
    assert pending in coins and '1234 sat' in coins and 'pending' in coins, coins
    assert wallet('change', *node) == next_change
    time.sleep(max(0, int(first['refreshed_at']) + 1.01 - time.time()))
    second = refresh()
    assert int(second['refreshed_at']) > int(first['refreshed_at'])
    assert (wallet('balance'), wallet('utxos'), wallet('history')) == (balance, coins, history)
    disconnected = rpc('getblockchaininfo')['bestblockhash']
    fork = rpc('getblockheader', disconnected)['previousblockhash']
    rpc('invalidateblock', fork)
    with sqlite3.connect(db) as conn:
        conn.execute("CREATE TRIGGER interrupt_replay BEFORE INSERT ON journal BEGIN SELECT RAISE(FAIL,'interrupted replay'); END")
    failed = subprocess.run(['./sigmoid-wallet', '--db', db, 'sync', 'wpkh', *node, 'sigmoid-scan', '0', '3'],
                            text=True, capture_output=True, timeout=60)
    assert failed.returncode and 'interrupted replay' in failed.stderr, failed
    assert saved() == second
    assert wallet('history') == history
    with sqlite3.connect(db) as conn:
        conn.execute('DROP TRIGGER interrupt_replay')
    wallet('sync', *node, 'sigmoid-scan', '0', '3')
    assert 'immature' not in wallet('history')
    assert wallet('balance').endswith('Spendable: 0 sat')
    rpc('reconsiderblock', fork)
    wallet('sync', *node, 'sigmoid-scan', '0', '3')
    assert (wallet('balance'), wallet('history')) == (balance, history)
    with sqlite3.connect(db) as conn:
        pair = conn.execute("SELECT receive,change FROM descriptors WHERE name='wpkh'").fetchone()
    fresh = db + '.rescan'
    subprocess.check_call(['./sigmoid-wallet', '--db', fresh, 'import-btc', 'wpkh', *node, *pair])
    subprocess.check_call(['./sigmoid-wallet', '--db', fresh, 'sync', 'wpkh', *node, 'sigmoid-scan', '0', '3'])
    for command in ('balance', 'history'):
        clean = subprocess.check_output(['./sigmoid-wallet', '--db', fresh, command, 'wpkh'], text=True).strip()
        assert wallet(command) == clean
    assert wallet('change', *node) != next_change
    replacement = rpc('bumpfee', pending, '{"fee_rate":10}', account='sigmoid-miner')['txid']
    wallet('sync', *node, 'sigmoid-scan', '0', '3')
    updated = wallet('history')
    assert pending not in updated and replacement in updated, updated
    assert wallet('status', pending).endswith(f'replaced by {replacement}')
    assert wallet('status', replacement).endswith(' pending')
    assert wallet('balance') == balance
    wallet('sync', *node, 'sigmoid-scan', '0', '3')
    assert wallet('history') == updated and wallet('balance') == balance
    with sqlite3.connect(db) as conn:
        rows = conn.execute("SELECT txid,vout,spender FROM ledger WHERE name='wpkh'").fetchall()
        assert len({(tx, index) for tx, index, _ in rows}) == len(rows)
        assert all(spender != pending for _, _, spender in rows)
        assert not conn.execute('SELECT 1 FROM journal WHERE txid IN (?,?)', (pending, replacement)).fetchall()


if __name__ == '__main__':
    check(*sys.argv[1:])
