from http.server import BaseHTTPRequestHandler, HTTPServer
import json
from pathlib import Path
import tempfile
from threading import Thread
import unittest

from test_profiles import ETH, PATH
from test_wallet import wallet

ROOT = '0x' + '12' * 32
TIP = '0x' + '34' * 32
TX = '0x' + '56' * 32
OTHER = '0x' + '78' * 20
VALUE = (1 << 180) + 123


class Replay(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_POST(self):
        data = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
        method, args = data['method'], data['params']
        self.server.calls.append((method, args))
        result = self.server.respond(method, args)
        body = json.dumps(dict(jsonrpc='2.0', id=data['id'], result=result)).encode()
        self.send_response(200)
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)


class Accounts(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        server = self.server = HTTPServer(('127.0.0.1', 0), Replay)
        server.respond = self.respond
        server.calls = []
        Thread(target=server.serve_forever, args=(0.02,), daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.port = str(server.server_port)
        self.chain = '0xaa36a7'
        self.canonical = TIP
        self.receipt = '0x1'

    def respond(self, method, args):
        if method == 'eth_getBlockByNumber':
            return {'hash': {'latest': TIP, '0x0': ROOT, '0x1': self.canonical}[args[0]]}
        if method == 'eth_getBlockByHash':
            if args[0] == ROOT:
                return dict(hash=ROOT, number='0x0', parentHash='0x' + '00' * 32, transactions=[])
            incoming = {'from': OTHER, 'to': ETH.lower(), 'hash': TX, 'blockHash': TIP, 'value': hex(VALUE)}
            return dict(hash=TIP, number='0x1', parentHash=ROOT, transactions=[incoming], baseFeePerGas='0x64')
        return {'eth_chainId': self.chain, 'eth_getBalance': hex(VALUE), 'eth_getTransactionCount': '0x7',
                'eth_getTransactionReceipt': dict(transactionHash=TX, blockHash=TIP, status=self.receipt)}[method]

    def create(self, name, chain='eth', net='sepolia'):
        args = ('--db', str(self.root / name))
        result = wallet(*args, 'create', 'alice', chain, '--network', net, ETH, '--path', PATH)
        self.assertEqual(result.returncode, 0, result.stderr)
        return args

    def test_snapshots(self):
        for chain, net, identity in [('eth', 'sepolia', '0xaa36a7'), ('eth', 'mainnet', '0x1'),
                                     ('hype', 'testnet', '0x3e6'), ('hype', 'mainnet', '0x3e7')]:
            self.chain = identity
            for db in ('first', 'recovered'):
                args = self.create(chain + net + db, chain, net)
                result = wallet(*args, 'evm-sync', 'alice', self.port, ROOT, '2')
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.decode().splitlines(), [f'Block: {TIP}', f'Balance (wei): {VALUE}',
                    'Pending nonce: 7', 'Base fee (wei): 100', 'Top-level history: complete',
                    f'1 {TX} {OTHER} -> {ETH.lower()} {VALUE} wei'])
                self.assertEqual(wallet(*args, 'evm-show', 'alice').stdout, result.stdout)
            self.assertIn(('eth_getBalance', [ETH.lower(), {'blockHash': TIP, 'requireCanonical': True}]), self.server.calls)

    def test_partial_and_reorg(self):
        args = self.create('partial')
        self.receipt = '0x0'
        sync = (*args, 'evm-sync', 'alice', self.port)
        result = wallet(*sync, ROOT, '1')
        self.assertIn(b'history: incomplete', result.stdout, result.stderr)
        self.assertNotIn(TX.encode(), result.stdout)
        self.canonical = ROOT
        self.assertNotEqual(wallet(*sync, ROOT, '2').returncode, 0)
        self.assertEqual(wallet(*args, 'evm-show', 'alice').stdout, result.stdout)
        self.chain = '0x1'
        self.assertNotEqual(wallet(*sync, ROOT, '2').returncode, 0)
        self.chain = '0xaa36a7'
        self.assertNotEqual(wallet(*self.create('wrong'), 'evm-sync', 'alice', self.port, TIP, '2').returncode, 0)
