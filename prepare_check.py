from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import sqlite3
import subprocess
import sys

from embit import psbt, script
from test_btc import command
from test_wallet import wallet
from test_mcp import agent, compare_preview, prepared


def check(db, port, cookie, address):
    node = ['--network', 'regtest', '--port', port, '--cookie', cookie]
    cli = [os.path.join(os.getenv('CORE_BIN', ''), 'bitcoin-cli'), '-regtest', '-conf=/dev/null',
           f'-rpcport={port}', f'-rpccookiefile={cookie}', 'getrawmempool']
    before = subprocess.check_output(cli)

    def prepare(name, *only):
        return wallet('--db', db, 'prepare', 'wpkh', *node, name, '--rate', '2', '1000', *only, address, '0.0001')

    with sqlite3.connect(db) as conn:
        point, = conn.execute("SELECT txid||':'||vout FROM ledger WHERE name='wpkh' AND status='confirmed'").fetchone()
    assert not wallet('--db', db, 'freeze', 'wpkh', point).returncode
    assert b'frozen' in wallet('--db', db, 'utxos', 'wpkh').stdout
    assert b'Spendable: 0 sat' in wallet('--db', db, 'balance', 'wpkh').stdout
    assert prepare('auto').returncode and prepare('manual', '--only', point).returncode
    payment = dict(kind='bitcoin', to=address, amount='10000', rate='2', fee_cap='1000')
    agent(db, 'wpkh', port, cookie=cookie, refused=True, **payment)
    agent(db, 'wpkh', port, cookie=cookie, refused=True, request='frozen', **payment)
    assert not wallet('--db', db, 'unfreeze', 'wpkh', point).returncode
    preview = agent(db, 'wpkh', port, cookie=cookie, **payment)
    payload = prepared(db, 'wpkh', port, payment, preview, cookie)
    assert preview['inputs'] == [dict(zip(('txid', 'vout'), point.split(':')))]
    for bad in ('', point + ',' + point, point + ',' + '00'*32 + ':0'):
        assert prepare('bad', '--only', bad).returncode
    manual = prepare('manual', '--only', point)
    assert not manual.returncode, manual
    assert manual.stdout.strip() == payload.encode()
    compare_preview(preview, ('--db', db), 'manual')
    assert [o['role'] for o in preview['review']['outputs']] == ['recipient', 'change']
    assert preview['review']['fee']['kind'] == 'exact'
    assert agent(db, 'wpkh', port, cookie=cookie, refused=True, plan='manual')['code'] == 'unsupported'
    vin, = psbt.PSBT.from_base64(manual.stdout.decode().strip()).tx.vin
    assert f'{vin.txid.hex()}:{vin.vout}' == point
    assert prepare('reserved', '--only', point).returncode
    assert wallet('--db', db, 'freeze', 'wpkh', point).returncode
    assert not wallet('--db', db, 'abandon', 'manual').returncode

    with sqlite3.connect(db) as conn:
        tip, = conn.execute("SELECT tip FROM checkpoints WHERE name='wpkh'").fetchone()
        conn.execute("UPDATE checkpoints SET tip='stale' WHERE name='wpkh'")
    stale = prepare('old')
    assert stale.returncode and not stale.stdout, stale
    with sqlite3.connect(db) as conn:
        conn.execute("UPDATE checkpoints SET tip=? WHERE name='wpkh'", (tip,))
    names = ['first', 'second']
    with ThreadPoolExecutor(2) as pool:
        results = list(pool.map(prepare, names))
    assert sum(r.returncode == 0 for r in results) == 1, results
    winner, = [name for name, result in zip(names, results) if not result.returncode]
    unsigned = results[names.index(winner)].stdout
    assert wallet('--db', db, 'export-psbt', winner).stdout == unsigned
    device = wallet('--db', db, 'export-device', winner)
    assert not device.returncode and device.stdout == unsigned and address.encode() in device.stderr, device
    assert prepare('third').returncode
    payment = psbt.PSBT.from_base64(unsigned.decode().strip())
    assert len(payment.inputs) == 1 and not payment.inputs[0].partial_sigs
    assert payment.tx.vout[0].script_pubkey == script.address_to_scriptpubkey(address)
    assert payment.tx.vout[0].value == 10000
    funded = sum(scope.utxo.value for scope in payment.inputs)
    assert 0 < payment.fee() <= 1000
    assert funded == sum(o.value for o in payment.tx.vout) + payment.fee()
    assert all(o.value >= 294 for o in payment.tx.vout)
    review = command(['btc', 'review', '--network', 'regtest'], unsigned)
    assert not review.returncode and address.encode() in review.stderr and f'{payment.fee()} sat'.encode() in review.stderr, review
    assert not wallet('--db', db, 'abandon', winner).returncode
    assert wallet('--db', db, 'export-psbt', winner).returncode
    retry = prepare('retry')
    assert not retry.returncode and retry.stdout != unsigned, retry
    assert not wallet('--db', db, 'abandon', 'retry').returncode
    assert subprocess.check_output(cli) == before


def race(source, port, cookie, address):
    db = Path(source).with_name('race.db')
    db.write_bytes(Path(source).read_bytes())
    sync = wallet('--db', str(db), 'sync', 'wpkh', '--network', 'regtest', '--port', port,
                  '--cookie', cookie, 'sigmoid-scan', '0', '3')
    assert not sync.returncode, sync.stderr
    args = dict(kind='bitcoin', to=address, amount='10000', rate='2', fee_cap='1000')
    a, b = agent(db, 'wpkh', port, cookie=cookie, request='first', race=dict(args, request='second'), **args)
    assert b and a['plan'] != b['plan']
    with sqlite3.connect(db) as conn:
        rows = conn.execute('SELECT plan,txid,vout FROM reservations JOIN agent_requests USING(plan)').fetchall()
        assert {plan for plan, _, _ in rows} == {a['plan'], b['plan']}
        assert len({(txid, vout) for _, txid, vout in rows}) == len(rows)


if __name__ == '__main__':
    if sys.argv[1] == 'race':
        race(*sys.argv[2:])
    else:
        check(*sys.argv[1:])
