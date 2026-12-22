import base64
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import subprocess
import tempfile
from threading import Event, Thread
import unittest

from embit import networks
from check import BINARY
from test_btc import fixture
from test_wallet import wallet

COOKIE = '__cookie__:' + 'ab' * 32
AUTH = 'Basic ' + base64.b64encode(COOKIE.encode()).decode()
GENESIS = '0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206'


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_POST(self):
        request = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
        self.server.calls.append((request['method'], request['params']))
        if self.headers.get('Authorization') != AUTH:
            self.send_error(401)
            return
        status, body = self.server.responses.pop(0)
        if body is None:
            self.server.done.wait(40)
            return
        delay, self.server.delay = self.server.delay, 0
        self.server.done.wait(delay)
        self.send_response(status)
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)


def rpc(value):
    return 200, json.dumps(dict(jsonrpc='2.0', id='sigmoid', result=value)).encode()


class Core(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / '.cookie'
        self.path.write_text(COOKIE)
        server = self.server = ThreadingHTTPServer(('127.0.0.1', 0), Handler)
        server.done = Event()
        server.calls = []
        server.delay = 0
        Thread(target=server.serve_forever, args=(0.02,), daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.addCleanup(server.done.set)

    def query(self, responses, command='check', *args):
        self.server.responses = list(responses)
        result = wallet('btc', command, '--network', 'regtest', '--port', str(self.server.server_port),
                        '--cookie', str(self.path), *args)
        for secret in (COOKIE, AUTH):
            self.assertNotIn(secret.encode(), result.stdout + result.stderr)
        return result

    def test_network(self):
        result = self.query([rpc({'chain': 'regtest'}), rpc(GENESIS)])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.server.calls, [('getblockchaininfo', []), ('getblockhash', [0])])
        self.assertEqual(result.stdout.strip(), b'Bitcoin Core: regtest')

    def test_slow_node(self):
        self.server.delay = 5
        result = self.query([rpc({'chain': 'regtest'}), rpc(GENESIS)])
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_missing_bitcoin_data(self):
        request, _ = fixture(1)
        address = request.tx.vout[0].script_pubkey.address(networks.NETWORKS['regtest'])
        args = ['--db', str(self.path.with_name('public.db'))]
        created = wallet(*args, 'create', 'alice', 'btc', '--network', 'regtest', address,
                         '--path', "m/84'/1'/0'/0/0")
        self.assertEqual(created.returncode, 0, created)
        node = ['--network', 'regtest', '--port', str(self.server.server_port), '--cookie', str(self.path)]
        policy = (200, b'{"id":"sigmoid","jsonrpc":"2.0","result":{"mempoolminfee":0.00001000,"minrelaytxfee":0.00000100}}')
        for command, name, tail in [('prepare', 'alice', ['pay', '--rate', '2', '1000', address, '0.0001']),
                                    ('preflight', 'pay', []), ('bump', 'pay', ['next', '500', '1000']),
                                    ('cpfp', 'pay', ['next', '0', '500', '1000'])]:
            self.server.responses = [rpc({'chain': 'regtest'}), rpc(GENESIS), policy]
            proc = subprocess.run([BINARY.with_name('sigmoid-wallet'), *args, command, name, *node, *tail],
                                  input=request.to_base64().encode(), capture_output=True, timeout=5)
            self.assertNotEqual(proc.returncode, 0, proc)
            self.assertFalse(proc.stdout)
            expected = 'No synced snapshot for alice. Run sync first' if command == 'prepare' else 'No plan named pay'
            self.assertEqual(proc.stderr, (expected + '\n').encode(), proc)

    def test_fee_units(self):
        node = [rpc({'chain': 'regtest'}), rpc(GENESIS)]
        policy = (200, b'{"id":"sigmoid","jsonrpc":"2.0","result":{"mempoolminfee":0.00001000,"minrelaytxfee":0.00000100}}')
        for raw, rounded in [('0.00002000', 2), ('0.00002001', 3), ('0.00000001', 1), ('42.94967295', 4294968)]:
            quote = (200, b'{"id":"sigmoid","jsonrpc":"2.0","result":{"feerate":' + raw.encode() + b'}}')
            result = self.query(node + [quote, policy], 'fees', '--blocks', '6')
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.decode().splitlines(), [
                f'Rate: {rounded} sat/vB', 'Mempool minimum: 1000 sat/kvB', 'Relay minimum: 100 sat/kvB'])
            self.assertEqual(self.server.calls[-2:], [('estimatesmartfee', [6]), ('getmempoolinfo', [])])
        self.assertIn(b'--rate', self.query(node + [rpc({'errors': ['No estimate']})], 'fees', '--blocks', '6').stderr)
        self.assertIn(b'Rate: 2 sat/vB', self.query(node + [policy], 'fees', '--rate', '2').stdout)
        for raw in ['0', '-1', '0.000000001', '42.94967296', '99999999999999999999', '"1"']:
            quote = (200, b'{"id":"sigmoid","jsonrpc":"2.0","result":{"feerate":' + raw.encode() + b'}}')
            self.assertEqual(self.query(node + [quote, policy], 'fees', '--blocks', '6').returncode, 1)
        for value in ['0', '-1', '4294967296', '1.5']:
            self.assertEqual(self.query(node + [policy], 'fees', '--rate', value).returncode, 1)
        high = rpc({'mempoolminfee': 0.00011, 'minrelaytxfee': 0.0001})
        self.assertIn(b'below', self.query(node + [high], 'fees', '--rate', '10').stderr)

    def test_incomplete_history(self):
        for statuses, message in [([{'pruned': True, 'initialblockdownload': True}], b'syncing'),
                                  ([{'pruned': True, 'initialblockdownload': False},
                                    {'private_keys_enabled': False}, {'descriptors': True},
                                    {'scanning': True}], b'scan in progress')]:
            self.server.responses = [rpc({'chain': 'regtest'}), rpc(GENESIS), *map(rpc, statuses)]
            result = wallet('--db', ':memory:', 'discover', 'test', '--network', 'regtest',
                            '--port', str(self.server.server_port), '--cookie', str(self.path), 'watch', '0', '3')
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn(message, result.stderr)
            self.assertFalse(result.stdout)

    def test_refusals(self):
        for replies, error in [([rpc({'chain': 'main'})], b'Wrong Bitcoin network'),
                               ([rpc({'chain': 'regtest'}), rpc('0' * 64)], b'genesis'),
                               ([(200, b'{')], b'Invalid'), ([(200, b'x' * 65537)], b'too large'),
                               ([(200, b'{"id":"wrong","jsonrpc":"2.0","result":{}}')], b'Invalid'),
                               ([(200, b'{"id":"sigmoid","jsonrpc":"2.0","id":"sigmoid","result":{}}')], b'Invalid'),
                               ([(200, json.dumps(dict(jsonrpc='2.0', id='sigmoid', error=COOKIE)).encode())], b'rejected'),
                               ([(302, b'')], b'transport'), ([(200, None)], b'timed out')]:
            with self.subTest(error=error):
                result = self.query(replies)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn(error, result.stderr)
                self.assertFalse(result.stdout)
        self.path.write_text('__cookie__:' + '00' * 32)
        self.assertIn(b'authentication failed', self.query([]).stderr)
