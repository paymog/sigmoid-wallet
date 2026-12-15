from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
import os
from decimal import Decimal
import sqlite3
import subprocess
import sys
from threading import Thread

from check import invoke
from embit.transaction import Transaction


def check(db, port, cookie, address):
    wallet = ['./sigmoid-wallet', '--db', db]
    node = ['--network', 'regtest', '--port', port, '--cookie', cookie]
    unsigned = subprocess.check_output([*wallet, 'prepare', 'wpkh', *node, 'send', '--rate', '2', '1000', address, '0.0001'])
    signed = invoke(['btc', 'sign', '--network', 'regtest'], unsigned)
    assert not signed.returncode, signed.stderr
    raw = subprocess.check_output([*wallet, 'preflight', 'send', *node], input=signed.stdout)
    txid = Transaction.parse(bytes.fromhex(raw.decode())).txid().hex()
    sends = []

    def state():
        with sqlite3.connect(db) as conn:
            return conn.execute("SELECT state,txid FROM plans JOIN submissions ON plan=id WHERE id='send'").fetchone()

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
            return subprocess.run([*wallet, 'broadcast', 'send', '--network', network, '--port', str(server.server_port),
                                   '--cookie', cookie], input=data, capture_output=True, timeout=20)

        try:
            assert broadcast(raw, 'mainnet').returncode and broadcast(raw + b'00').returncode
            assert not sends
            lost = broadcast(raw)
            assert lost.returncode and not lost.stdout and state() == ('attempting', txid), lost
            assert subprocess.run([*wallet, 'abandon', 'send'], capture_output=True).returncode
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
                                          f'-rpccookiefile={cookie}', '-rpcwallet=sigmoid-scan', *args])
        return json.loads(result, parse_float=Decimal) if result.strip() else None

    def report(cmd, *args):
        return subprocess.check_output([*wallet, cmd, 'wpkh', *args], text=True, timeout=90).strip()

    def snapshot(expected, locks):
        report('sync', *node, 'sigmoid-scan', '0', '3')
        status = report('status', txid)
        assert status.splitlines()[1] == f'{txid} {expected}', status
        sats = sum(int(o['amount'] * 100000000) for o in rpc('listunspent', '1'))
        assert report('balance').endswith(f'Spendable: {sats} sat')
        with sqlite3.connect(db) as conn:
            assert conn.execute("SELECT count(*) FROM reservations WHERE plan='send'").fetchone() == (locks,)

    assert report('balance').endswith('Spendable: 0 sat')
    snapshot('pending', 1)
    block, = rpc('generatetoaddress', '1', address)
    snapshot('mined 1', 0)
    rpc('invalidateblock', block)
    snapshot('detached pending', 1)
    rpc('reconsiderblock', block)
    snapshot('mined 1', 0)
    rpc('generatetoaddress', '1', address)
    snapshot('mined 2', 0)


if __name__ == '__main__':
    check(*sys.argv[1:])
