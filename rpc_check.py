import base64
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import tempfile
from threading import Event, Thread
import unittest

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
            self.server.done.wait(6)
            return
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
