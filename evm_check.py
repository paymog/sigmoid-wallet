from http.server import BaseHTTPRequestHandler, HTTPServer
import json
from pathlib import Path
import sqlite3
import subprocess
import tempfile
from threading import Thread
import unittest

from eth_utils import keccak
import rlp

from check import BINARY, invoke
from test_profiles import ETH, PATH
from test_results import check_bad_caps, check_fee_cap, check_payment_time, check_refresh, stored_preview, view, without_previews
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

    def test_refresh_time(self):
        args = self.create('refresh')
        check_refresh(args, lambda: wallet(*args, 'evm-sync', 'alice', self.port, ROOT, '2'),
                      ('evm-show', 'alice'), 'evm_accounts')
        self.server.respond = lambda method, params: ('0x' + '01' * 32 if method == 'eth_call'
                                                      else self.respond(method, params))
        check_refresh(args, lambda: wallet(*args, 'evm-token', 'alice', self.port, 'coin', '0x' + 'ab' * 20, '-'),
                      ('evm-token-show', 'alice', 'coin'), 'erc20')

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

    def test_preview(self):
        for hyper in (False, True):
            with self.subTest(hyper=hyper):
                self.preview(hyper)

    def preview(self, hyper):
        self.chain = '0x3e6' if hyper else '0xaa36a7'
        args = self.create('preview-hype', 'hype', 'testnet') if hyper else self.create('preview')
        scenario = ''
        simulated = False
        maximum = 2**256 - 1

        def word(n):
            return dict(status='0x1', returnData=f'0x{n:064x}')

        def respond(method, params):
            nonlocal simulated
            if method == 'eth_getBlockByNumber':
                tag = params[0]
                if tag == '0x2' or (tag == 'latest' and simulated and scenario == 'advance'):
                    return dict(hash=TX, number='0x2')
                if tag == 'latest' and not simulated and scenario == 'inconsistent':
                    return dict(hash=TIP, number='0x0')
                if tag == '0x1' and scenario == 'reorg':
                    return dict(hash=TX, number='0x1')
                return dict(self.respond(method, params), number='0x0' if tag == '0x0' else '0x1')
            if method == 'eth_getBlockByHash' and params[0] == TX:
                return dict(hash=TX, number='0x2')
            if method == 'eth_getCode':
                return '0x01' if scenario == 'occupied' else '0x'
            if method in ('eth_getBalance', 'eth_getTransactionCount') and params[0] != ETH.lower():
                return '0x0'
            if method == 'eth_estimateGas':
                return '0x5208'
            if method == 'eth_call':
                return '0x'
            if method != 'eth_simulateV1':
                return self.respond(method, params)
            simulated = True
            if scenario == 'race':
                with sqlite3.connect(args[1]) as writer:
                    writer.execute("UPDATE evm_plans SET raw='0x02' WHERE id='rent'")
            if scenario == 'unsupported':
                return dict(code=-32601, message='private node text')
            calls = [word(maximum), word(0), dict(status='0x1', returnData='0x'), word(0), word(maximum)]
            if scenario == 'missing':
                calls.pop(0)
            if scenario == 'extra':
                calls.append(word(1))
            if scenario == 'failed':
                calls[2] = dict(status='0x0', error=dict(code=-3200, message='private node text'))
            if scenario == 'conflict':
                calls[2]['error'] = dict(code=-3200)
            if scenario == 'malformed':
                calls[3]['returnData'] = '0x' + 'g' * 64
            if scenario == 'oversize':
                calls[0]['returnData'] += '00'
            if scenario == 'short':
                calls[0] = dict(status='0x1')
            return [dict(parentHash=TX if scenario in ('wrong', 'advanced-parent') else TIP,
                         number='0x3' if scenario in ('height', 'advanced-parent') else '0x2', calls=calls)]

        self.server.respond = respond
        for cmd in [('evm-sync', 'alice', self.port, ROOT, '2'),
                    ('evm-prepare', 'alice', self.port, 'rent', OTHER, '0x1', '0x1', '0x100', '0x2000000')]:
            result = wallet(*args, *cmd)
            self.assertEqual(result.returncode, 0, result.stderr)
        db = sqlite3.connect(args[1])
        self.addCleanup(db.close)
        saved = without_previews(args[1])
        for scenario in ('ok', 'advance', 'advanced-parent', 'inconsistent', 'unsupported', 'wrong', 'height', 'reorg', 'missing', 'extra',
                         'failed', 'conflict', 'oversize', 'short', 'malformed', 'occupied'):
            with self.subTest(scenario=scenario):
                simulated = False
                self.server.calls.clear()
                result = wallet(*args, 'evm-preview', 'rent', self.port)
                self.assertEqual(result.returncode, 0, result.stderr)
                report = json.loads(result.stdout)
                self.assertNotIn(b'private node text', result.stdout)
                self.assertEqual(report['fee'], {'max': str(21000 * 256)})
                self.assertEqual(without_previews(args[1]), saved)
                stored = stored_preview(self, args, 'rent', report)
                self.assertEqual(stored['synced'], {'id': TIP})
                self.assertEqual(stored['observation'], 'unknown' if not report['point'] else
                                 'same' if report['point']['id'] == TIP else 'changed')
                if scenario == 'ok':
                    with db:
                        db.execute("UPDATE evm_accounts SET tip=?", (TX,))
                    self.assertEqual(json.loads(view(*args, 'preview', 'rent').stdout)['result']['observation'], 'changed')
                    with db:
                        db.execute("UPDATE evm_accounts SET tip=?", (TIP,))
                if scenario == 'ok' or (hyper and scenario in ('advance', 'advanced-parent')):
                    self.assertEqual(report['status'], 'complete', report)
                    expected = (TX, '2') if scenario == 'advanced-parent' else (TIP, '1')
                    self.assertEqual(report['point'], dict(kind='block', id=expected[0], height=expected[1]))
                    self.assertEqual([c['delta'] for c in report['changes']], [str(-maximum), str(maximum)])
                    request, tag = next(p for m, p in self.server.calls if m == 'eth_simulateV1')
                    self.assertEqual(tag, 'latest' if hyper else dict(blockHash=TIP, requireCanonical=True))
                    self.assertEqual(request['blockStateCalls'][0]['calls'][2], {
                        'from': ETH.lower(), 'nonce': '0x7', 'to': OTHER, 'value': '0x1', 'data': '0x',
                        'gas': '0x5208', 'gasPrice': '0x0'})
                elif scenario in ('short', 'malformed', 'oversize'):
                    self.assertEqual(report['status'], 'partial', report)
                    self.assertEqual([c['account'] for c in report['missing']], [ETH.lower()])
                    self.assertEqual([c['account'] for c in report['changes']], [OTHER])
                else:
                    self.assertEqual(report['status'], 'failed' if scenario == 'failed' else 'unavailable', report)
                    self.assertEqual(report['changes'], [])
                    self.assertTrue(report['reason'])
        self.assertNotEqual(wallet(*args, 'evm-preview', 'unknown', self.port).returncode, 0)
        self.chain = '0x1'
        self.assertIn(b'Wrong EVM chain ID', wallet(*args, 'evm-preview', 'rent', self.port).stderr)
        self.chain = '0x3e6' if hyper else '0xaa36a7'
        with db:
            db.execute("UPDATE evm_plans SET nonce='8'")
        self.assertIn(b'nonce does not match', wallet(*args, 'evm-preview', 'rent', self.port).stderr)
        with db:
            db.execute("UPDATE evm_plans SET nonce='7'")
        scenario = 'race'
        previous = db.execute('SELECT * FROM previews').fetchall()
        result = wallet(*args, 'evm-preview', 'rent', self.port)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b'changed during simulation', result.stderr)
        self.assertEqual(json.loads(result.stdout)['status'], 'complete')
        self.assertEqual(db.execute('SELECT * FROM previews').fetchall(), previous)

    def test_nonce_families(self):
        args = self.create('families', 'hype', 'testnet')
        self.chain = '0x3e6'
        nonce = 7

        def respond(method, params):
            if method == 'eth_getTransactionReceipt' and params[0] == TX:
                return self.respond(method, params)
            replies = {'eth_getCode': '0x', 'eth_estimateGas': '0x5208', 'eth_call': '0x',
                       'eth_getTransactionCount': hex(nonce), 'eth_getTransactionReceipt': None,
                       'eth_getTransactionByHash': None}
            if method == 'eth_sendRawTransaction':
                return '0x' + keccak(hexstr=params[0]).hex()
            return replies[method] if method in replies else self.respond(method, params)

        self.server.respond = respond

        def sync(name):
            result = wallet(*args, 'evm-sync', name, self.port, ROOT, '2')
            self.assertEqual(result.returncode, 0, result.stderr)

        def prepare(name, plan):
            return wallet(*args, 'evm-prepare', name, self.port, plan, OTHER, '0x1', '0x1', '0x100', '0x2000000')

        sync('alice')
        raw = '0x02' + rlp.encode([998, 7, 1, 256, 21000, bytes.fromhex(OTHER[2:]), 1, b'', []]).hex()
        signed = invoke(['hype', 'sign', '--network', 'testnet'], raw.encode())
        self.assertEqual(signed.returncode, 0, signed.stderr)
        packet = signed.stdout.decode().strip()
        txid = '0x' + keccak(hexstr=packet).hex()
        db = sqlite3.connect(args[1])
        self.addCleanup(db.close)
        # v0.2.0 allowed the same sender and nonce under different trusted blocks.
        with db:
            db.execute("CREATE TABLE evm_plans(id TEXT PRIMARY KEY,name TEXT,genesis TEXT,sender TEXT,nonce TEXT,block TEXT,raw TEXT,state TEXT DEFAULT 'prepared',UNIQUE(genesis,sender,nonce))")
            db.execute('CREATE TABLE evm_attempts(plan TEXT PRIMARY KEY,txid TEXT UNIQUE,signed TEXT)')
            db.execute("INSERT INTO evm_plans VALUES('rent','alice',?,?,'7',?,?,'submitted')",
                       (ROOT, ETH.lower(), TIP, raw))
            db.execute("INSERT INTO evm_attempts VALUES('rent',?,?)", (txid, packet))
        identity = check_fee_cap(args, 'rent', None)
        self.assertIn(b'reserved by plan rent', prepare('alice', 'duplicate').stderr)
        speed = ('evm-speed-up', 'rent', self.port, 'faster')
        for tip, price in ((1, 282), (2, 281)):
            self.assertIn(b'10%', wallet(*args, *speed, hex(tip), hex(price), '0x2000000').stderr)
        result = wallet(*args, 'create', 'bob', 'hype', '--network', 'testnet', ETH, '--path', PATH)
        self.assertEqual(result.returncode, 0, result.stderr)
        result = wallet(*args, 'evm-sync', 'bob', self.port, TIP, '2')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(b'reserved by plan rent', prepare('bob', 'alias').stderr)
        with db:
            db.execute("INSERT INTO evm_plans VALUES('other','bob',?,?,'7',?,?,'prepared')",
                       (TIP, ETH.lower(), TIP, raw))
        old = db.execute('SELECT * FROM evm_plans ORDER BY id').fetchall()
        nonce = 8
        sync('alice')
        failed = prepare('alice', 'rent')
        self.assertNotEqual(failed.returncode, 0)
        self.assertEqual(db.execute('SELECT * FROM evm_plans ORDER BY id').fetchall(), old)
        saved = prepare('alice', 'next')
        self.assertEqual(saved.returncode, 0, saved.stderr)
        self.assertEqual(db.execute("SELECT id,name,genesis,sender,nonce,block,raw,state FROM evm_plans WHERE nonce='7' ORDER BY id").fetchall(), old)
        self.assertEqual(check_fee_cap(args, 'rent', None), identity)
        check_fee_cap(args, 'next', 0x2000000)
        self.assertEqual(db.execute('SELECT * FROM evm_attempts').fetchall(), [('rent', txid, packet)])
        nonce = 7
        sync('alice')
        conflict = prepare('alice', 'unrelated')
        self.assertNotEqual(conflict.returncode, 0)
        self.assertIn(b'rent', conflict.stderr)
        self.assertIn(b'other', conflict.stderr)
        self.assertIn(b'Conflicting plans', wallet(*args, *speed, '0x2', '0x11a', '0x2000000').stderr)
        retry = subprocess.run([BINARY.with_name('sigmoid-wallet'), *args, 'evm-submit', 'rent', self.port],
                               input=signed.stdout, capture_output=True, timeout=10)
        self.assertEqual(retry.stdout, f'{txid} submitted\n'.encode(), retry.stderr)
        self.assertIn(('eth_sendRawTransaction', [packet]), self.server.calls)
        self.chain = '0xaa36a7'
        result = wallet(*args, 'create', 'sep', 'eth', '--network', 'sepolia', ETH, '--path', PATH)
        self.assertEqual(result.returncode, 0, result.stderr)
        sync('sep')
        other = prepare('sep', 'separate')
        self.assertEqual(other.returncode, 0, other.stderr)
        self.assertIn(b'reserved by plan separate', prepare('sep', 'again').stderr)
        for parent in ('gone', 'rent'):
            with db:
                db.execute("UPDATE evm_plans SET kind='speed-up',original=? WHERE id='separate'", (parent,))
            self.assertIn(b'Conflicting plans for this nonce: separate', prepare('sep', 'broken').stderr)

    def test_family_observations(self):
        args = self.create('observations')
        replies = {'eth_getCode': '0x', 'eth_estimateGas': '0x5208', 'eth_call': '0x'}
        self.server.respond = lambda method, params: replies[method] if method in replies else self.respond(method, params)

        def ok(*command):
            result = wallet(*args, *command)
            self.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout

        ok('evm-sync', 'alice', self.port, ROOT, '2')
        raw = ok('evm-prepare', 'alice', self.port, 'rent', OTHER, '0x1', '0x1', '0x100', '0x2000000')
        fast = ok('evm-speed-up', 'rent', self.port, 'fast', '0x2', '0x11a', hex(2**256 - 1))
        check_fee_cap(args, 'fast', 2**256 - 1)
        check_fee_cap(args, 'rent', 0x2000000)
        check_bad_caps(args, 'evm_plans', 256)
        db = sqlite3.connect(args[1])
        self.addCleanup(db.close)
        with db:
            db.execute('CREATE TABLE evm_attempts(plan TEXT PRIMARY KEY,txid TEXT UNIQUE,signed TEXT)')
            for name, data in [('rent', raw), ('fast', fast)]:
                signed = invoke(['eth', 'sign', '--network', 'sepolia'], data).stdout.decode().strip()
                txid = '0x' + keccak(hexstr=signed).hex()
                db.execute('INSERT INTO evm_attempts VALUES(?,?,?)', (name, txid, signed))
        first, second = [r[0] for r in db.execute('SELECT txid FROM evm_attempts ORDER BY rowid')]
        posts = []
        reads = []
        pending = {}
        head = '0x' + 'ab' * 32

        def replay(method, params):
            if method == 'eth_getBlockByNumber' and params[0] == 'latest':
                return dict(hash=TIP, number='0x1')
            if method == 'eth_getBlockByNumber' and params[0] == '0x2':
                return dict(hash=head, number='0x2')
            if method == 'eth_getTransactionReceipt':
                reads.append(params[0])
                if delayed and len(reads) <= 2:
                    return None
                return receipts.get(params[0])
            if method == 'eth_getTransactionByHash':
                return pending.get(params[0])
            if method == 'eth_getTransactionCount':
                return hex(8 if params[-1] == 'pending' and pending else nonce)
            if method == 'eth_sendRawTransaction':
                posts.append(params[0])
                return second
            return self.respond(method, params)

        def states():
            return dict(db.execute('SELECT id,state FROM evm_plans'))

        def refused():
            before = states()
            proc = subprocess.run([BINARY.with_name('sigmoid-wallet'), *args, 'evm-submit', 'fast', self.port],
                                  capture_output=True, input=signed.encode(), timeout=10)
            self.assertNotEqual(proc.returncode, 0, proc)
            self.assertIn(b'status is unknown', proc.stderr)
            self.assertEqual(states(), before)
            self.assertEqual(posts, [])

        self.server.respond = replay
        receipt = dict(transactionHash=first, blockHash=head, blockNumber='0x2', status='0x1', **{'from': ETH})
        delayed, nonce = False, 8
        receipts = {first: receipt, second: dict(receipt, transactionHash=second)}
        refused()
        for bad in [{'from': OTHER}, {'transactionHash': second}, {'blockHash': TIP}]:
            receipts = {first: {**receipt, **bad}}
            refused()
        nonce = 7
        receipts = {first: receipt}
        refused()
        receipts = {}
        self.canonical = head
        refused()
        self.canonical = TIP
        for item in [dict(hash=second, blockHash=None, **{'from': ETH}),
                     dict(hash=first, blockHash=None, **{'from': OTHER})]:
            pending[first] = item
            refused()
        nonce = 6
        pending[first] = dict(hash=first, blockHash=None, **{'from': ETH})
        premature = subprocess.run([BINARY.with_name('sigmoid-wallet'), *args, 'evm-submit', 'fast', self.port],
                                   capture_output=True, input=signed.encode(), timeout=10)
        self.assertIn(b'nonce conflict', premature.stdout, premature.stderr)
        self.assertEqual(posts, [])
        nonce = 7
        pending = {tx: dict(hash=tx, blockHash=None, **{'from': ETH}) for tx in (first, second)}
        saved = check_payment_time(args, 'rent', 'evm-status', 'rent', self.port)
        self.chain = '0x1'
        self.assertNotEqual(wallet(*args, 'evm-status', 'rent', self.port).returncode, 0)
        self.assertEqual(json.loads(view(*args, 'outcome', 'rent').stdout)['result'], saved)
        self.chain = '0xaa36a7'
        response = ok('evm-status', 'rent', self.port)
        self.assertIn(first.encode(), response)
        self.assertIn(second.encode(), response)
        self.assertEqual(states(), {'rent': 'pending', 'fast': 'pending'})
        pending = {}
        receipts = {first: receipt}
        nonce = 8
        with db:
            db.execute("UPDATE evm_plans SET refreshed_at=1")
            db.execute("CREATE TRIGGER crash AFTER UPDATE OF state ON evm_plans WHEN NEW.id='fast' BEGIN SELECT RAISE(ROLLBACK,'interrupted save'); END")
        interrupted = wallet(*args, 'evm-status', 'fast', self.port)
        self.assertNotEqual(interrupted.returncode, 0)
        self.assertEqual(db.execute('SELECT refreshed_at FROM evm_plans').fetchall(), [(1,), (1,)])
        self.assertEqual(states(), {'rent': 'pending', 'fast': 'pending'})
        with db:
            db.execute('DROP TRIGGER crash')
        delayed = True
        reads.clear()
        result = ok('evm-status', 'fast', self.port)
        self.assertIn(first.encode() + b' confirmed at 2 ', result)
        self.assertIn(b'plan rent', result)
        self.assertEqual(reads, [second, first] * 2)
        self.assertEqual(states(), {'rent': 'confirmed at 2 ' + head, 'fast': 'nonce conflict'})

    def test_cancel_estimate(self):
        args = self.create('cancel')
        replies = {'eth_getCode': '0x', 'eth_estimateGas': '0x5208', 'eth_call': '0x'}
        self.server.respond = lambda method, params: replies[method] if method in replies else self.respond(method, params)
        sync = wallet(*args, 'evm-sync', 'alice', self.port, ROOT, '2')
        self.assertEqual(sync.returncode, 0, sync.stderr)
        original = wallet(*args, 'evm-prepare', 'alice', self.port, 'rent', OTHER, '0x1', '0x1', '0x100', '0x2000000')
        self.assertEqual(original.returncode, 0, original.stderr)
        cancel = (*args, 'evm-cancel', 'rent', self.port, 'stop', '0x2', '0x11a')
        cost = 25000 * 282
        replies['eth_estimateGas'] = hex(25000)
        self.assertIn(b'budget', wallet(*cancel, hex(cost - 1)).stderr)
        replies['eth_getBalance'] = hex(cost - 1)
        self.assertIn(b'Insufficient balance', wallet(*cancel, hex(cost)).stderr)
        replies['eth_getBalance'] = hex(cost)
        replies['eth_getCode'] = '0x00'
        self.assertIn(b'Unexpected recipient code', wallet(*cancel, hex(cost)).stderr)
        replies['eth_getCode'] = '0x'
        result = wallet(*cancel, hex(2**256 - 1))
        self.assertEqual(result.returncode, 0, result.stderr)
        check_fee_cap(args, 'stop', 2**256 - 1)
        check_fee_cap(args, 'rent', 0x2000000)
        fields = [11155111, 7, 2, 282, 25000, bytes.fromhex(ETH[2:]), 0, b'', []]
        self.assertEqual(result.stdout.strip(), b'0x02' + rlp.encode(fields).hex().encode())
        with sqlite3.connect(args[1]) as db:
            rows = db.execute('SELECT id,original,kind,raw FROM evm_plans ORDER BY id').fetchall()
        self.assertEqual(rows, [('rent', 'rent', 'original', original.stdout.decode().strip()),
                                ('stop', 'rent', 'cancellation', result.stdout.decode().strip())])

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
            prepare += (OTHER, '0x1', '0x1', '0x100', hex(2**256 - 1))
            detached = int(tip, 16)
            self.assertIn(b'Stale', wallet(*args, *prepare).stderr)
            detached, nonce = None, 8
            self.assertIn(b'Stale nonce', wallet(*args, *prepare).stderr)
            nonce = 7
            signed = invoke(['hype', 'sign', '--network', 'testnet'], ok(*prepare))
            check_fee_cap(args, 'rent', 2**256 - 1)
            self.assertEqual(signed.returncode, 0, signed.stderr)
            if not token:
                ok('evm-token', 'alice', self.port, 'coin', '0x' + 'ab' * 20, '6')
                collision = wallet(*args, 'evm-token-prepare', 'alice', self.port, 'token', 'coin', *prepare[4:])
                self.assertIn(b'reserved by plan rent', collision.stderr)
                with sqlite3.connect(args[1]) as db:
                    self.assertFalse(db.execute("SELECT 1 FROM sqlite_master WHERE name='token_plans'").fetchone())
            else:
                collision = wallet(*args, 'evm-prepare', 'alice', self.port, 'native', *prepare[5:])
                self.assertIn(b'reserved by plan rent', collision.stderr)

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
            check_payment_time(args, 'rent', 'evm-status', 'rent', self.port)
            self.assertIn(b' pending', ok('evm-status', 'rent', self.port))
            self.assertIn(b' pending', submit().stdout)
            self.assertEqual(posts, [signed.stdout.decode().strip()])
            pending = False
            self.assertIn(b' missing; pending pool unknown', ok('evm-status', 'rent', self.port))
            self.assertIn(b' submitted', submit().stdout)
            self.assertEqual(posts, [signed.stdout.decode().strip()] * 2)
            confirmed = True
            inconsistent = wallet(*args, 'evm-status', 'rent', self.port)
            self.assertIn(b'status is unknown', inconsistent.stderr)
            nonce = 8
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
