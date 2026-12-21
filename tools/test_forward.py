import unittest
from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler, HTTPServer
from threading import Thread
from unittest.mock import patch

from tools import forward


class ForwardTest(unittest.TestCase):
    def test_forward(self):
        calls = []

        class Stub(BaseHTTPRequestHandler):
            def do_POST(self):
                body = self.rfile.read(int(self.headers['Content-Length']))
                calls.append((self.path, body))
                self.send_response(307 if self.path == '/info' else 201)
                self.send_header('Location', '/redirected')
                self.end_headers()
                self.wfile.write(b'x' * 33 if self.path == '/' else body)

        with self.assertRaises(ValueError):
            forward.server(0, 'http://127.0.0.1')
        with HTTPServer(('127.0.0.1', 0), Stub) as stub, \
                forward.server(0, f'https://127.0.0.1:{stub.server_port}') as relay, \
                patch.object(forward, 'HTTPSConnection', HTTPConnection), \
                patch.object(forward, 'LIMIT', 32):
            for server in (stub, relay):
                Thread(target=server.serve_forever, daemon=True).start()
            try:
                def post(path, body=b'{}'):
                    conn = HTTPConnection(*relay.server_address, timeout=3)
                    conn.request('POST', path, body, {'Content-Type': 'application/json'})
                    reply = conn.getresponse()
                    self.assertIsNone(reply.getheader('Location'))
                    return reply.status, reply.read()

                self.assertEqual(post('/exchange', b'{"id":1}'), (201, b'{"id":1}'))
                self.assertEqual(post('/info'), (307, b'{}'))
                self.assertEqual(post('/', b'x' * 33)[0], 413)
                self.assertEqual(post('/')[0], 502)
                self.assertEqual(post('https://elsewhere.invalid/')[0], 404)
                self.assertEqual(calls, [('/exchange', b'{"id":1}'), ('/info', b'{}'), ('/', b'{}')])
            finally:
                relay.shutdown()
                stub.shutdown()
