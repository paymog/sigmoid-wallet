import base64
from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
from pathlib import Path
import socket
import subprocess
import tempfile
from threading import Thread
import time
import unittest

from solders.transaction import Transaction
from check import BINARY, invoke
from sol_check import DEV, SOL
from test_wallet import wallet


def port():
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        return sock.getsockname()[1]


class Validator(unittest.TestCase):
    def rpc(self, method, *args):
        conn = HTTPConnection('127.0.0.1', self.node_port, timeout=5)
        try:
            conn.request('POST', '/', json.dumps(dict(id=1, jsonrpc='2.0', method=method, params=args)),
                         {'Content-Type': 'application/json'})
            return json.load(conn.getresponse())['result']
        finally:
            conn.close()

    def until(self, ready, seconds=60):
        deadline = time.monotonic() + seconds
        while time.monotonic() < deadline:
            self.assertIsNone(self.node.poll(), 'Validator exited')
            try:
                if ready():
                    return
            except (ConnectionError, KeyError):
                pass
            time.sleep(0.5)
        self.fail('Timed out waiting for validator')

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.node_port = port()
        self.node = subprocess.Popen(['solana-test-validator', '--quiet', '--bind-address', '127.0.0.1',
            '--gossip-host', '127.0.0.1', '--rpc-port', str(self.node_port), '--faucet-port', str(port()),
            '--mint', SOL.split(':')[3], '--ledger', str(self.root / 'ledger')], cwd=tmp.name)
        self.addCleanup(self.node.wait, 30)
        self.addCleanup(self.node.terminate)
        self.until(lambda: self.rpc('getHealth') == 'ok')
        self.assertNotEqual(self.rpc('getGenesisHash'), DEV)
        self.sends = []
        owner = self

        class Bridge(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_POST(self):
                req = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
                method = req['method']
                # The isolated validator generates a fresh genesis. Only the fixture supplies the devnet identity.
                if method == 'getGenesisHash':
                    reply = dict(result=DEV)
                else:
                    conn = HTTPConnection('127.0.0.1', owner.node_port, timeout=5)
                    try:
                        conn.request('POST', '/', json.dumps(req), {'Content-Type': 'application/json'})
                        reply = json.load(conn.getresponse())
                    finally:
                        conn.close()
                if method == 'sendTransaction':
                    owner.sends.append(reply)
                    if len(owner.sends) == 1 and 'result' in reply:
                        return
                body = json.dumps(dict(reply, id=req['id'], jsonrpc='2.0')).encode()
                self.send_response(200)
                self.send_header('Content-Length', str(len(body)))
                self.end_headers()
                self.wfile.write(body)

        server = HTTPServer(('127.0.0.1', 0), Bridge)
        Thread(target=server.serve_forever, args=(0.02,), daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.port = str(server.server_port)
        self.db = str(self.root / 'original')
        self.ok('import', 'payer', SOL)

    def ok(self, *args):
        result = wallet('--db', self.db, *args)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.decode().strip()

    def prepare(self, plan):
        report = self.ok('sol-sync', 'payer', self.port, '10').splitlines()
        block = report[1].split()[-1]
        tx = self.ok('sol-prepare', 'payer', self.port, plan, '4wBqpZM9xaSheZzJSMawUKKwhdpChKbZ5eu5ky4Vigw',
                     '2000000', '5000', block)
        signed = invoke(['sol', 'sign', '--network', 'devnet', '--blockhash', block], tx.encode())
        self.assertEqual(signed.returncode, 0, signed.stderr)
        return signed.stdout, int(report[2].split()[-1])

    def submit(self, plan, data):
        return subprocess.run([BINARY.with_name('sigmoid-wallet'), '--db', self.db, 'sol-submit', plan, self.port],
                              input=data, capture_output=True, timeout=20)

    def test_lifecycle(self):
        signed, _ = self.prepare('rent')
        raw = base64.b64decode(signed)
        tx = Transaction.from_bytes(raw)
        tx.verify()
        sig = str(tx.signatures[0])
        for offset in (1, -1):
            changed = bytearray(raw)
            changed[offset] ^= 1
            self.assertNotEqual(self.submit('rent', base64.b64encode(changed)).returncode, 0)
        self.assertFalse(self.sends)
        simulation = self.rpc('simulateTransaction', base64.b64encode(raw).decode(), {'encoding': 'base64', 'sigVerify': True})
        self.assertIsNone(simulation['value']['err'])
        self.assertNotEqual(self.submit('rent', signed).returncode, 0)
        self.assertEqual(self.sends[0]['result'], sig)
        self.until(lambda: (self.rpc('getSignatureStatuses', [sig])['value'][0] or {}).get('confirmationStatus') == 'finalized')
        self.assertEqual(self.ok('sol-status', 'rent', self.port), sig + ' finalized')
        self.assertEqual(self.submit('rent', signed).stdout.decode().strip(), sig + ' finalized')
        self.assertEqual(len(self.sends), 1)
        with self.assertRaises(KeyError):
            self.rpc('sendTransaction', base64.b64encode(changed).decode(), {'encoding': 'base64'})
        self.db = str(self.root / 'restored')
        self.ok('import', 'payer', SOL)
        self.assertIn(sig + ' ok', self.ok('sol-sync', 'payer', self.port, '10'))
        stale, expiry = self.prepare('stale')
        self.until(lambda: self.rpc('getBlockHeight', {'commitment': 'finalized'}) > expiry, 180)
        self.assertTrue(self.submit('stale', stale).stdout.endswith(b' expired\n'))
        self.assertEqual(len(self.sends), 1)
