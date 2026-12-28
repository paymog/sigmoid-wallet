from decimal import Decimal
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys

from embit import networks, psbt, script

from broadcast_check import isolated
from check import invoke
from test_results import view
from test_wallet import wallet


def check(db, port, cookie, address):
    isolated(os.environ['SIGMOID_TEST_ROOT'], port, db, cookie)
    csv = Path(db).with_name('pay.csv')
    node = ['--network', 'regtest', '--port', port, '--cookie', cookie]
    args = ['--db', db]
    public = ['./sigmoid-wallet', *args]
    sync = [*public, 'sync', 'wpkh', *node, 'sigmoid-scan', '0', '3']
    subprocess.check_output(sync)
    cli = [os.path.join(os.getenv('CORE_BIN', ''), 'bitcoin-cli'), '-regtest', '-conf=/dev/null',
           '-rpcconnect=127.0.0.1', f'-rpcport={port}', f'-rpccookiefile={cookie}']

    def rpc(*params):
        return json.loads(subprocess.check_output([*cli, *params]), parse_float=Decimal)

    def prepare(text, cap='1000'):
        csv.write_bytes(text.encode())
        return wallet(*args, 'prepare', 'wpkh', *node, 'batch', '--rate', '2', cap, '--batch', str(csv))

    def snapshot():
        with sqlite3.connect(db) as conn:
            return [conn.execute(f'SELECT * FROM {table} ORDER BY rowid').fetchall()
                    for table in ('plans', 'reservations', 'cursors')]

    header = 'address,amount,reference\n'
    first = f'{address},0.0001,invoice A\n'
    second = f'{address},0.00010000,invoice B\n'
    good = header + first + second + f'{address},0.00010001,\n'
    foreign = script.address_to_scriptpubkey(address).address(networks.NETWORKS['main'])
    initial = snapshot()
    for text, reason in [
        (first, 'Row 1'), (header, 'Row 2'), (header + first * 2, 'Row 3: duplicate payment with row 2'),
        (header + first + f'{address},0.00010000,\n', 'Row 3: duplicate payment with row 2'),
        (header + f'{address},0.0001,\n' + second, 'Row 3: duplicate payment with row 2'),
        (header + f'{address},0.00000001,', 'Row 2: zero or dust'), (header + f'{address},0,', 'Row 2: zero or dust'),
        (header + first + f'{address},21000000,', 'Row 3: total exceeds'),
        (header + f'{foreign},1,', 'Row 2: invalid address'), (good + 'bad,1,last', 'Row 5: invalid address'),
        (header + first + '\n' + second, 'Row 3'), (header + first.rstrip() + ',extra', 'Row 2'),
        (header + f'{address},1,"quoted"', 'Row 2'), (header + f'{address},1,' + 'a' * 65, 'Row 2'),
        (header + f'{address},1,λ', 'Row 2'), (header + f'{address},1,label\r', 'Row 2'),
        (header + ''.join(f'{address},1,{i}\n' for i in range(129)), 'Row 130'), ('a' * 24577, '24 KiB'),
        *((header + f'{address},{value},', 'Row 2: invalid BTC') for value in
          ('1e-3', '+1', '-1', '01', ' 1', '1 ', '1.', '.1', '0.000100001', '21000000.00000001', str(2**256 - 1))),
        (good, 'fee cap'),
    ]:
        result = prepare(text, '1' if text == good else '1000')
        assert result.returncode and reason.encode() in result.stderr and not result.stdout, (reason, result)
        assert snapshot() == initial, reason

    def reconcile():
        query = [*args, 'reconcile', 'batch']
        a, b = wallet(*query), view(*query)
        assert (a.returncode, a.stdout) == (b.returncode, b.stdout), (a, b)
        return json.loads(a.stdout)

    result = prepare(good.replace('\n', '\r\n'))
    assert not result.returncode, result
    unsigned = result.stdout.strip()
    p = psbt.PSBT.from_base64(unsigned.decode())
    assert b'invoice' not in p.serialize()
    csv.unlink()
    expected = [{'row': str(i + 2), 'reference': label, 'address': address, 'sats': str(amount), 'output_index': str(i)}
                for i, (label, amount) in enumerate([('invoice A', 10000), ('invoice B', 10000), ('', 10001)])]
    saved = reconcile()['result']
    assert saved['rows'] == expected and saved['state'] == 'prepared', saved
    assert saved['total'] == '30001' and saved['fee'] == str(p.fee()) and saved['cap'] == '1000', saved
    for index in (0, -1):
        changed = psbt.PSBT.from_base64(unsigned.decode())
        changed.outputs[index].value += 1
        with sqlite3.connect(db) as conn:
            conn.execute("UPDATE plans SET psbt=? WHERE id='batch'", (changed.to_base64(),))
        assert 'outputs differ' in reconcile()['error']['message']
    with sqlite3.connect(db) as conn:
        conn.execute("UPDATE plans SET psbt=? WHERE id='batch'", (unsigned.decode(),))
    signed = invoke(['btc', 'sign', '--network', 'regtest'], unsigned)
    assert not signed.returncode, signed.stderr
    raw = subprocess.check_output([*public, 'preflight', 'batch', *node], input=signed.stdout)
    txid = subprocess.check_output([*public, 'broadcast', 'batch', *node], input=raw).decode().strip()
    block, = rpc('generatetoaddress', '1', address)
    mined = rpc('getrawtransaction', txid, 'true', block)
    assert len(mined['vout']) == len(expected) + 1
    for i, (out, core) in enumerate(zip(p.tx.vout, mined['vout'], strict=True)):
        assert core['n'] == i and core['scriptPubKey']['hex'] == out.script_pubkey.data.hex()
        assert core['value'] * 100000000 == out.value
        if i < len(expected):
            assert core['scriptPubKey']['address'] == expected[i]['address'] and out.value == int(expected[i]['sats'])
    subprocess.check_output(sync)
    assert reconcile()['result'] == dict(saved, state='mined', submitted=True, confirmed=True)

    # Spend only the new change, leaving less than the dust threshold after fees.
    amount = p.tx.vout[-1].value - 250
    csv.write_text(header + f'{address},{Decimal(amount) / 100000000:.8f},')
    exact = subprocess.check_output([*public, 'prepare', 'wpkh', *node, 'exact-batch', '--rate', '2', '250',
                                     '--only', f'{txid}:{len(expected)}', '--batch', str(csv)])
    assert len(psbt.PSBT.from_base64(exact.decode().strip()).outputs) == 1
    receipt = json.loads(view(*args, 'reconcile', 'exact-batch').stdout)['result']
    assert receipt['fee'] == '250' and receipt['total'] == str(amount)
    subprocess.check_output([*public, 'abandon', 'exact-batch'])
    print(f'Batch: reconciled every output of {txid}')


if __name__ == '__main__':
    check(*sys.argv[1:])
