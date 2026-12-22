from http.server import BaseHTTPRequestHandler, HTTPServer
import json
from pathlib import Path
import subprocess
import tempfile
from threading import Thread
import unittest

from eth_utils import keccak

from check import BINARY, invoke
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
        fields = {'error': result} if isinstance(result, dict) and 'code' in result else {'result': result}
        body = json.dumps(dict(jsonrpc='2.0', id=data['id'], **fields)).encode()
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
            self.server.calls.clear()
            nonce = ['Pending nonce: 7'] if chain == 'eth' else ['Balance read at or after this block', 'Latest nonce: 7']
            for db in ('first', 'recovered'):
                args = self.create(chain + net + db, chain, net)
                result = wallet(*args, 'evm-sync', 'alice', self.port, ROOT, '2')
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.decode().splitlines(), [f'Block: {TIP}', f'Balance (wei): {VALUE}',
                    *nonce, 'Base fee (wei): 100', 'Top-level history: complete',
                    f'1 {TX} {OTHER} -> {ETH.lower()} {VALUE} wei'])
                self.assertEqual(wallet(*args, 'evm-show', 'alice').stdout, result.stdout)
            tag = {'blockHash': TIP, 'requireCanonical': True} if chain == 'eth' else 'latest'
            self.assertIn(('eth_getBalance', [ETH.lower(), tag]), self.server.calls)
            self.assertIn(('eth_getTransactionCount', [ETH.lower(), 'pending' if chain == 'eth' else 'latest']), self.server.calls)

    def test_nonzero_anchor_does_not_prove_genesis(self):
        self.chain = '0x3e6'
        args = self.create('nonzero', 'hype', 'testnet')
        result = wallet(*args, 'evm-sync', 'alice', self.port, TIP, '3')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(b'history: incomplete', result.stdout)
        self.assertIn(('eth_getBlockByHash', [ROOT, True]), self.server.calls)

    def test_hyper_identity(self):
        args = (*self.create('identity', 'hype', 'testnet'), 'evm-sync', 'alice', self.port, ROOT, '1')
        for chain, named, canonical, message in [
                ('0x3e7', None, ROOT, b'Wrong EVM chain ID'),
                ('0x3e6', None, ROOT, b'Unknown HyperEVM anchor'),
                ('0x3e6', {'code': -32603, 'message': 'not found'}, ROOT, b'recent trusted block'),
                ('0x3e6', {'hash': TIP, 'number': '0xa'}, ROOT, b'anchor is not canonical'),
                ('0x3e6', {'hash': ROOT, 'number': '0xa'}, TIP, b'anchor is not canonical')]:
            replies = {'eth_chainId': chain, 'eth_getBlockByHash': named, 'eth_getBlockByNumber': {'hash': canonical}}
            self.server.respond = lambda method, params: replies[method]
            result = wallet(*args)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(message, result.stderr)

    def test_ethereum_identity(self):
        args = (*self.create('identity'), 'evm-sync', 'alice', self.port, ROOT, '1')
        for chain, root, message in [('0x3e6', {'code': -32603, 'message': 'invalid block height: 0'}, b'Wrong EVM chain ID'),
                                     ('0xaa36a7', {'hash': TIP}, b'Wrong EVM genesis')]:
            replies = {'eth_chainId': chain, 'eth_getBlockByNumber': root}
            self.server.respond = lambda method, params: replies[method]
            result = wallet(*args)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(message, result.stderr)

    def test_hyper_moving_head(self):
        def block(height):
            return f'0x{height:064x}'

        def respond(method, params):
            height = 100 + len(self.server.calls)
            if method == 'eth_chainId':
                return '0x3e6'
            if method == 'eth_getBlockByNumber':
                if params[0] == '0x0':
                    return {'code': -32603, 'message': 'invalid block height: 0'}
                n = height if params[0] == 'latest' else int(params[0], 16)
                return {'hash': block(n) if n != detached else TIP}
            if method == 'eth_getBlockByHash':
                n = int(params[0], 16)
                return dict(hash=block(n), number=hex(n), parentHash=block(n - 1), transactions=[], baseFeePerGas='0x64')
            if method == 'eth_call':
                data = params[0].get('data')
                if not data:
                    return '0x'
                return block(6 if data == '0x313ce567' else 1)
            if method == 'eth_sendRawTransaction':
                posts.append(params[0])
                return '0x' + keccak(hexstr=params[0]).hex()
            if method == 'eth_getTransactionByHash':
                return {'hash': params[0], 'from': ETH, 'blockHash': None} if pending else None
            if method == 'eth_getTransactionReceipt':
                if confirmed:
                    return {'transactionHash': params[0], 'from': ETH, 'blockHash': block(height),
                            'blockNumber': hex(height), 'status': '0x1'}
                return None
            return {'eth_getBalance': hex(VALUE), 'eth_getCode': '0x', 'eth_getTransactionCount': hex(nonce),
                    'eth_estimateGas': '0x5208'}[method]

        self.server.respond = respond
        for token in (False, True):
            posts = []
            pending = confirmed = False
            nonce, detached = 7, None
            args = self.create(str(token), 'hype', 'testnet')

            def ok(*cmd):
                result = wallet(*args, *cmd)
                self.assertEqual(result.returncode, 0, result.stderr)
                return result.stdout

            snapshot = ok('evm-sync', 'alice', self.port, block(100), '1')
            self.assertIn(b'history: incomplete', snapshot)
            self.assertIn(b'Balance read at or after this block', snapshot)
            self.assertIn(f'Balance (wei): {VALUE}'.encode(), snapshot)
            self.assertEqual(snapshot, ok('evm-show', 'alice'))
            tip = snapshot.splitlines()[0].split()[-1]
            if token:
                record = ok('evm-token', 'alice', self.port, 'coin', '0x' + 'ab' * 20, '6')
                self.assertIn(b'balance read at or after block: ' + tip, record)
                self.assertEqual(record, ok('evm-token-show', 'alice', 'coin'))
                prepare = ('evm-token-prepare', 'alice', self.port, 'rent', 'coin')
            else:
                prepare = ('evm-prepare', 'alice', self.port, 'rent')
            prepare += (OTHER, '0x1', '0x1', '0x100', '0x2000000')
            detached = int(tip, 16)
            self.assertIn(b'Stale', wallet(*args, *prepare).stderr)
            detached, nonce = None, 8
            self.assertIn(b'Stale nonce', wallet(*args, *prepare).stderr)
            nonce = 7
            signed = invoke(['hype', 'sign', '--network', 'testnet'], ok(*prepare))
            self.assertEqual(signed.returncode, 0, signed.stderr)

            def submit():
                return subprocess.run([BINARY.with_name('sigmoid-wallet'), *args, 'evm-submit', 'rent', self.port],
                                      input=signed.stdout, capture_output=True, timeout=10)

            if token:
                detached = int(tip, 16)
                self.assertIn(b'Stale token simulation', submit().stderr)
                self.assertFalse(posts)
                detached = None
            self.assertIn(b' submitted', submit().stdout)
            pending = True
            self.assertIn(b' pending', ok('evm-status', 'rent', self.port))
            self.assertIn(b' pending', submit().stdout)
            self.assertEqual(posts, [signed.stdout.decode().strip()])
            pending = False
            self.assertIn(b' missing', ok('evm-status', 'rent', self.port))
            self.assertIn(b' submitted', submit().stdout)
            self.assertEqual(posts, [signed.stdout.decode().strip()] * 2)
            confirmed = True
            self.assertIn(b' confirmed at ', ok('evm-status', 'rent', self.port))

        self.assertNotIn(('eth_getBlockByNumber', ['0x0', False]), self.server.calls)
        for method, params in self.server.calls:
            if method in ('eth_call', 'eth_getBalance', 'eth_getCode', 'eth_getTransactionCount', 'eth_estimateGas'):
                self.assertEqual(params[-1], 'latest', method)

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
