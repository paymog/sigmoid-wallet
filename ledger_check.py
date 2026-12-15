from decimal import Decimal
import json
import os
from pathlib import Path
import subprocess
import sys


def check(db, port, cookie, pending, next_change):
    node = ['--network', 'regtest', '--port', port, '--cookie', cookie]

    def wallet(command, *args):
        return subprocess.check_output(['./sigmoid-wallet', '--db', db, command, 'wpkh', *args],
                                       text=True, timeout=60).strip()

    def rpc(*args):
        cli = Path(os.getenv('CORE_BIN', '')) / 'bitcoin-cli'
        result = subprocess.check_output([str(cli), '-regtest', '-conf=/dev/null', f'-rpcport={port}',
                                          f'-rpccookiefile={cookie}', '-rpcwallet=sigmoid-scan', *args])
        return json.loads(result, parse_float=Decimal)

    wallet('sync', *node, 'sigmoid-scan', '0', '3')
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
    wallet('sync', *node, 'sigmoid-scan', '0', '3')
    assert (wallet('balance'), wallet('utxos'), wallet('history')) == (balance, coins, history)


if __name__ == '__main__':
    check(*sys.argv[1:])
