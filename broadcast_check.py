from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
import os
from pathlib import Path
from decimal import Decimal
import sqlite3
import subprocess
import sys
from threading import Thread

from check import command, invoke
from test_results import check_payment_time, view
from embit import psbt
from embit.transaction import Transaction


def isolated(root, port, db, cookie):
    root = Path(root).resolve(strict=True)
    if not root.name.startswith('sigmoid-core.') or str(port) != os.environ.get('SIGMOID_TEST_PORT'):
        raise ValueError('Expected the disposable regtest node')
    for supplied, relative in [(db, 'public.db'), (cookie, 'regtest/.cookie')]:
        if Path(supplied).resolve(strict=True) != root / relative:
            raise ValueError('Path outside disposable regtest root')
    cli = os.path.join(os.getenv('CORE_BIN', ''), 'bitcoin-cli')
    args = [cli, '-regtest', '-conf=/dev/null', '-rpcconnect=127.0.0.1', f'-rpcport={port}', f'-rpccookiefile={cookie}']
    info = json.loads(subprocess.check_output([*args, 'getnetworkinfo']))
    if info['networkactive'] or info['connections']:
        raise ValueError('Expected a disconnected node')
    log = json.loads(subprocess.check_output([*args, 'getrpcinfo']))['logpath']
    if Path(log).resolve() != root / 'regtest/debug.log':
        raise ValueError('Core is outside the disposable test root')


def check(db, port, cookie, address, profile, scan):
    isolated(os.environ['SIGMOID_TEST_ROOT'], port, db, cookie)
    plan = 'send-' + profile
    child = 'replacement-' + profile
    wallet = ['./sigmoid-wallet', '--db', db]
    node = ['--network', 'regtest', '--port', port, '--cookie', cookie]
    subprocess.check_call([*wallet, 'sync', profile, *node, scan, '0', '3'])
    unsigned = subprocess.check_output([*wallet, 'prepare', profile, *node, plan, '--rate', '2', '1000', address, '0.0001'])
    signed = invoke(['btc', 'sign', '--network', 'regtest'], unsigned)
    assert not signed.returncode, signed.stderr
    raw = subprocess.check_output([*wallet, 'preflight', plan, *node], input=signed.stdout)
    txid = Transaction.parse(bytes.fromhex(raw.decode())).txid().hex()
    sends = []

    def state():
        with sqlite3.connect(db) as conn:
            return conn.execute('SELECT state,txid FROM plans JOIN submissions ON plan=id WHERE id=?', (plan,)).fetchone()

    class Proxy(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_POST(self):
            body = self.rfile.read(int(self.headers['Content-Length']))
            request = json.loads(body)
            method = request['method']
            if method == 'sendrawtransaction':
                sends.append((state(), request['params']))
            conn = HTTPConnection('127.0.0.1', int(port), timeout=5)
            conn.request('POST', self.path, body, {'Authorization': self.headers['Authorization'], 'Content-Type': 'application/json'})
            response = conn.getresponse()
            data = response.read()
            conn.close()
            if method == 'sendrawtransaction' or (sends and method == 'gettransaction' and self.server.drop):
                if method == 'gettransaction':
                    self.server.drop = False
                return
            self.send_response(response.status)
            self.send_header('Content-Length', str(len(data)))
            self.end_headers()
            self.wfile.write(data)

    with HTTPServer(('127.0.0.1', 0), Proxy) as server:
        server.drop = True
        Thread(target=server.serve_forever, daemon=True).start()

        def broadcast(data, network='regtest'):
            return subprocess.run([*wallet, 'broadcast', plan, '--network', network, '--port', str(server.server_port),
                                   '--cookie', cookie], input=data, capture_output=True, timeout=20)

        try:
            assert broadcast(raw, 'mainnet').returncode and broadcast(raw + b'00').returncode
            assert not sends
            lost = broadcast(raw)
            assert lost.returncode and not lost.stdout and state() == ('attempting', txid), lost
            assert subprocess.run([*wallet, 'abandon', plan], capture_output=True).returncode
            for _ in range(2):
                result = broadcast(raw)
                assert result.returncode == 0 and result.stdout.decode().strip() == txid, result
            assert state() == ('submitted', txid)
            assert sends == [(('attempting', txid), [raw.decode().strip()])], sends
        finally:
            server.shutdown()

    def rpc(*args):
        cli = os.path.join(os.getenv('CORE_BIN', ''), 'bitcoin-cli')
        result = subprocess.check_output([cli, '-regtest', '-conf=/dev/null', f'-rpcport={port}',
                                          f'-rpccookiefile={cookie}', f'-rpcwallet={scan}', *args])
        return json.loads(result, parse_float=Decimal) if result.strip() else None

    def report(cmd, *args):
        return subprocess.check_output([*wallet, cmd, profile, *args], text=True, timeout=90).strip()

    def snapshot(expected, locks):
        report('sync', *node, scan, '0', '3')
        status = report('status', txid)
        assert status.splitlines()[1] == f'{txid} {expected}', status
        sats = sum(int(o['amount'] * 100000000) for o in rpc('listunspent', '1'))
        balance = report('balance')
        assert balance.endswith(f'Spendable: {sats} sat'), (balance, sats, report('history'), rpc('listunspent', '1'))
        with sqlite3.connect(db) as conn:
            assert conn.execute('SELECT count(*) FROM reservations WHERE plan=?', (plan,)).fetchone() == (locks,)

    assert report('balance').endswith('Spendable: 0 sat')
    saved = check_payment_time(('--db', db), plan, 'sync', profile, *node, scan, '0', '3')
    wrong = subprocess.run([*wallet, 'sync', profile, '--network', 'mainnet', *node[2:], scan, '0', '3'],
                           capture_output=True, timeout=20)
    assert wrong.returncode and json.loads(view('--db', db, 'outcome', plan).stdout)['result'] == saved
    snapshot('pending', 1)
    def bump(fee, cap, error=None):
        result = subprocess.run([*wallet, 'bump', plan, *node, child, str(fee), str(cap)],
                                capture_output=True, timeout=20)
        if error:
            assert result.returncode and error in result.stderr and not result.stdout, result
        else:
            assert not result.returncode, result.stderr
        return result.stdout

    bump(1000, 999, b'outside limits')
    bump(5000000000, 5000000000, b'insufficient change')
    original = psbt.PSBT.from_base64(unsigned.decode().strip())
    original.inputs[0].sequence = 0xffffffff
    with sqlite3.connect(db) as conn:
        conn.execute('UPDATE plans SET psbt=? WHERE id=?', (original.to_base64(), plan))
    bump(1000, 1000, b'Nonreplaceable')
    with sqlite3.connect(db) as conn:
        conn.execute('UPDATE plans SET psbt=? WHERE id=?', (unsigned.decode().strip(), plan))
    replacement = bump(1000, 1000)
    updated = psbt.PSBT.from_base64(replacement.decode().strip())
    assert updated.fee() == 1000 and updated.tx.vout[0].serialize() == original.tx.vout[0].serialize()
    approval = command(['btc', 'review', '--network', 'regtest'], unsigned)
    stale = command(['btc', 'sign', '--network', 'regtest', '--approve', approval.stdout.decode().strip()], replacement)
    assert stale.returncode and not stale.stdout, stale
    signed = invoke(['btc', 'sign', '--network', 'regtest'], replacement)
    assert not signed.returncode, signed.stderr
    checked = subprocess.check_output([*wallet, 'preflight', child, *node], input=signed.stdout)
    old = txid
    txid = subprocess.check_output([*wallet, 'broadcast', child, *node], input=checked).decode().strip()
    assert txid != old and txid == Transaction.parse(bytes.fromhex(checked.decode())).txid().hex()
    snapshot('pending', 1)
    assert report('status', old).endswith(f'replaced by {txid}')
    def cpfp(index, fee, cap):
        return subprocess.run([*wallet, 'cpfp', child, *node, 'accelerate-' + profile,
                               str(index), str(fee), str(cap)], capture_output=True, timeout=15)

    assert cpfp(0, 2000, 3000).returncode
    assert cpfp(1, 2000, 2999).returncode
    assert cpfp(1, updated.tx.vout[1].value - 100, updated.tx.vout[1].value + 1000).returncode
    with sqlite3.connect(db) as conn:
        recipients, = conn.execute('SELECT recipients FROM plans WHERE id=?', (child,)).fetchone()
        conn.execute("UPDATE plans SET recipients='00' WHERE id=?", (child,))
    mismatched = cpfp(1, 2000, 3000)
    assert mismatched.returncode and b'Not parent change' in mismatched.stderr, mismatched
    with sqlite3.connect(db) as conn:
        conn.execute('UPDATE plans SET recipients=? WHERE id=?', (recipients, child))
    package = cpfp(1, 2000, 3000)
    assert not package.returncode and b'Parent: 1000 sat  Child: 2000 sat  Package: 3000 sat' in package.stderr, package
    extra = psbt.PSBT.from_base64(package.stdout.decode().strip())
    assert extra.fee() == 2000 and extra.tx.vin[0].txid.hex() == txid and extra.tx.vin[0].vout == 1
    assert extra.tx.vout[0].script_pubkey != updated.tx.vout[1].script_pubkey
    signed = invoke(['btc', 'sign', '--network', 'regtest'], package.stdout)
    assert not signed.returncode, signed.stderr
    kid = 'accelerate-' + profile
    final = subprocess.check_output([*wallet, 'preflight', kid, *node], input=signed.stdout)
    kid_id = subprocess.check_output([*wallet, 'broadcast', kid, *node], input=final).decode().strip()
    entry = rpc('getmempoolentry', kid_id)
    assert entry['fees']['ancestor'] * 100000000 == 3000, entry
    block, = rpc('generatetoaddress', '1', address)
    assert {txid, kid_id} <= set(rpc('getblock', block)['tx'])
    snapshot('mined 1', 0)
    rpc('invalidateblock', block)
    snapshot('detached pending', 1)
    rpc('reconsiderblock', block)
    snapshot('mined 1', 0)
    rpc('generatetoaddress', '1', address)
    snapshot('mined 2', 0)
    assert report('status', old).endswith(f'conflicted with {txid}')
    bump(2000, 2000, b'rejected')
    change = updated.tx.vout[-1]
    assert change.value == updated.inputs[0].witness_utxo.value - 10000 - 1000
    history = report('history')
    assert f'{txid}:1 {change.value} sat' in history and f'spent by {txid}' in history, history
    print(f'{profile}: confirmed replacement {txid} with {change.value} sat change')


if __name__ == '__main__':
    check(*sys.argv[1:], 'wpkh', 'sigmoid-scan')
    check(*sys.argv[1:], 'tr', 'sigmoid-tap')
