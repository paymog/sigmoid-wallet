from http.server import BaseHTTPRequestHandler, HTTPServer
import json
import sqlite3
from pathlib import Path
import tempfile
from threading import Thread
import unittest
import time
import subprocess
from check import BINARY

from eth_account import Account
from hyperliquid.utils.signing import sign_spot_transfer_action
from check import PHRASE, check_substitution, invoke

from test_hype import ACTION, MAINNET_ACTION
from test_profiles import ETH, PATH
from test_results import check_payment_time, check_refresh, view
from test_wallet import wallet
from test_mcp import agent, compare_preview, prepared


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_POST(self):
        data = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
        result = self.server.respond(self.path, data)
        if result is None:
            return
        body = json.dumps(result).encode()
        self.send_response(200)
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)


class Hyper(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        server = HTTPServer(('127.0.0.1', 0), Handler)
        server.respond = self.respond
        Thread(target=server.serve_forever, args=(0.02,), daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.port = str(server.server_port)
        self.action = ACTION
        self.scale = 8
        self.balance = dict(coin='HYPE', token=150, total='1000000000.12345678', hold='0.00000001')
        self.escrow = {}
        self.posts = []
        self.reply = None
        self.rows = [dict(time=1000, hash='0x' + '12'*32, delta=dict(type='spotTransfer', token='HYPE',
            user=ETH, destination=ACTION['destination'], amount='1.23'))]

    def respond(self, path, data):
        if path == '/exchange':
            self.posts.append(data)
            return self.reply
        assert path == '/info'
        if data['type'] == 'spotMeta':
            return dict(tokens=[dict(name='HYPE', index=150, tokenId=self.action['token'][5:], weiDecimals=self.scale)])
        assert data['user'] == ETH.lower()
        if data['type'] == 'spotClearinghouseState':
            return dict(balances=[self.balance] if self.balance else [], **self.escrow)
        assert data['type'] == 'userNonFundingLedgerUpdates'
        return [row for row in self.rows if row['time'] >= data['startTime']]

    def create(self, name, net='testnet'):
        self.args = ('--db', str(self.root / name))
        result = wallet(*self.args, 'create', 'alice', 'hype', '--network', net, ETH, '--path', PATH)
        self.assertEqual(result.returncode, 0, result.stderr)

    def sync(self, start='0'):
        return wallet(*self.args, 'hyper-sync', 'alice', self.port, start)

    def prepare(self, amount, dest=ACTION['destination'], plan='rent'):
        return wallet(*self.args, 'hyper-prepare', 'alice', self.port, plan, dest, amount)

    def test_mcp_spot(self):
        self.create('preview')
        payment = dict(kind='hypercore', to=ACTION['destination'], amount='123000000')
        result = agent(self.args[1], 'alice', self.port, **payment)
        action = json.loads(prepared(self.args[1], 'alice', self.port, payment, result))
        cli = json.loads(self.prepare('1.23000000').stdout)
        self.assertEqual(action, dict(cli, time=action['time']))
        compare_preview(result, self.args, 'rent')
        self.assertFalse(self.posts)

    def payment(self, net):
        self.action = MAINNET_ACTION if net == 'mainnet' else ACTION
        self.create(net, net)
        before = time.time_ns() // 1000000
        result = self.prepare(self.action['amount'])
        self.assertEqual(result.returncode, 0, result.stderr)
        action = json.loads(result.stdout)
        self.assertLessEqual(before, action['time'])
        self.assertLessEqual(action['time'], time.time_ns() // 1000000)
        self.assertEqual(action, dict(self.action, time=action['time']))
        self.assertNotEqual(self.prepare('1', plan='duplicate').returncode, 0)
        args = ['hype', 'sign', '--network', net]
        check_substitution(self, args, result.stdout, json.dumps(dict(action, amount='1')).encode())
        signed = invoke(args, result.stdout)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        Account.enable_unaudited_hdwallet_features()
        account = Account.from_mnemonic(PHRASE, account_path=PATH)
        signature = sign_spot_transfer_action(account, action.copy(), net == 'mainnet')
        self.assertEqual(json.loads(signed.stdout), dict(action=action, nonce=action['time'], signature=signature))
        return signed.stdout

    def submit(self, data):
        return subprocess.run([BINARY.with_name('sigmoid-wallet'), *self.args, 'hyper-submit', 'rent', self.port],
                              input=data, capture_output=True, timeout=15)

    def test_guarded_handoff(self):
        for name, reply in [('lost', None), ('accepted', dict(status='ok', response=dict(type='default')))]:
            with self.subTest(name=name):
                self.root = self.root / name
                self.root.mkdir()
                self.reply = reply
                signed = self.payment('testnet')

                def plan():
                    return json.loads(view(*self.args, 'plan', 'rent').stdout)['result']

                before = plan()
                args = [BINARY.with_name('sigmoid-wallet'), *self.args, 'submit-plan', '1', 'rent',
                        before['identity'], 'alice', 'testnet', self.port]
                result = subprocess.run(args, input=signed, capture_output=True, timeout=5)
                after = plan()
                self.assertEqual(after['identity'], before['identity'])
                self.assertFalse(after['confirmed'])
                if reply is None:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse(result.stdout)
                    self.assertEqual(after['state'], 'ambiguous')
                    self.assertIsNone(after['submitted'])
                else:
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(after['state'], 'accepted')
                    self.assertTrue(after['submitted'])
                    self.assertEqual(json.loads(result.stdout)['result'],
                                     dict(identity=before['identity'], signed=True, submitted=True,
                                          confirmed=False, state='accepted', txid=''))
                retry = subprocess.run(args, input=signed, capture_output=True, timeout=5)
                self.assertEqual(json.loads(retry.stdout)['error']['code'], 'usage')
                self.assertEqual(self.posts, [json.loads(signed)])
                saved = check_payment_time(self.args, 'rent', 'hyper-status', 'rent', self.port)
                self.action = MAINNET_ACTION
                self.assertNotEqual(wallet(*self.args, 'hyper-status', 'rent', self.port).returncode, 0)
                self.assertEqual(json.loads(view(*self.args, 'outcome', 'rent').stdout)['result'], saved)
                self.action = ACTION
                self.posts.clear()

    def test_lost(self):
        signed = self.payment('testnet')
        doc = json.loads(signed)
        altered = json.loads(signed)
        altered['action']['amount'] = '2'
        self.assertNotEqual(self.submit(json.dumps(altered, separators=(',', ':')).encode()).returncode, 0)
        altered = json.loads(signed)
        altered['signature']['r'] = '0x1'
        self.assertNotEqual(self.submit(json.dumps(altered, separators=(',', ':')).encode()).returncode, 0)
        self.assertFalse(self.posts)
        self.assertNotEqual(self.submit(signed).returncode, 0)
        self.assertEqual(self.submit(signed).stdout, b'ambiguous\n')
        self.assertEqual(self.posts, [doc])
        delta = dict(self.rows[0]['delta'], nonce=doc['nonce']-1, amount=doc['action']['amount'])
        self.rows = [dict(time=doc['nonce']+5, hash='0x'+'56'*32, delta=delta)]
        self.assertEqual(wallet(*self.args, 'hyper-status', 'rent', self.port).stdout, b'ambiguous\n')
        delta['nonce'] += 1
        for change in (dict(type='deposit'), dict(user=ACTION['destination']), dict(destination=ETH),
                       dict(token='USDC'), dict(amount='1.23456788'), dict(nonce=str(doc['nonce']))):
            self.rows[0]['delta'] = dict(delta, **change)
            self.assertEqual(self.submit(signed).stdout, b'ambiguous\n', change)
        self.action = MAINNET_ACTION
        self.assertNotEqual(self.submit(signed).returncode, 0)
        self.action = ACTION
        self.rows[0]['delta'] = delta
        self.rows.append(self.rows[0])
        self.assertNotEqual(self.submit(signed).returncode, 0)
        self.rows.pop()
        self.assertEqual(self.submit(signed).stdout, b'confirmed\n')
        evidence = self.rows
        self.rows = []
        self.assertEqual(self.submit(signed).stdout, b'confirmed\n')
        self.rows = evidence
        self.assertEqual(self.posts, [doc])
        self.create('restored')
        self.assertIn(self.rows[0]['hash'].encode(), self.sync().stdout)

    def test_exchange(self):
        for i, (reply, status) in enumerate([
                (dict(status='ok', response=dict(type='default')), b'accepted\n'),
                (dict(status='err', response='insufficient balance'), b'rejected\n'),
                (dict(status='err', response='Duplicate nonce'), b'ambiguous\n'),
                (dict(status='ok', response={}), b'ambiguous\n')]):
            self.root = self.root / str(i)
            self.root.mkdir()
            self.reply = reply
            signed = self.payment('mainnet')
            for _ in range(2):
                result = self.submit(signed)
                self.assertEqual(result.stdout, status, result.stderr)
            self.assertEqual(len(self.posts), i+1)

    def test_prepare(self):
        for net in ('mainnet', 'testnet'):
            self.payment(net)

    def test_refusals(self):
        self.create('refusals')
        for dest in (ETH.lower(), '0x' + '00'*20, '0x12', ACTION['destination'].upper()):
            self.assertNotEqual(self.prepare('1', dest).returncode, 0)
        for value in ('0', '1.123456789', '1e5', '1000000000.12345678'):
            self.assertNotEqual(self.prepare(value).returncode, 0)
        self.action = MAINNET_ACTION
        self.assertNotEqual(self.prepare('1').returncode, 0)
        self.action = ACTION
        self.assertEqual(self.prepare('1000000000.12345677').returncode, 0)

    def test_exact_units(self):
        self.create('limits')
        self.balance.update(total='184467440737.09551615', hold='184467440737.09551616')
        self.assertNotEqual(self.prepare('0.00000001').returncode, 0)
        self.balance.update(total='1', hold='1.00000001')
        self.assertNotEqual(self.prepare('0.00000001').returncode, 0)
        self.balance.update(total='184467440737.09551615', hold='0')
        for bad in ('184467440737.09551616', '0.000000001', '01', '1.', '.1', '1.1.1'):
            self.assertNotEqual(self.prepare(bad).returncode, 0)
        self.assertEqual(self.prepare(self.balance['total']).returncode, 0)

    def test_restore(self):
        for net, self.action in [('mainnet', MAINNET_ACTION), ('testnet', ACTION)]:
            for db in ('saved', 'fresh'):
                self.create(net + db, net)
                report = self.sync()
                self.assertEqual(report.returncode, 0, report.stderr)
                self.assertEqual(report.stdout.decode().splitlines(), [self.action['token'],
                    'Available (10^-8 HYPE): 100000000012345677', 'Transfer history: complete',
                    f"1000 {self.rows[0]['hash']} {ETH.lower()} -> {ACTION['destination']} 1.23 HYPE"])
                self.assertEqual(wallet(*self.args, 'hyper-show', 'alice').stdout, report.stdout)

    def test_refresh_time(self):
        self.create('refresh')
        check_refresh(self.args, self.sync, ('hyper-show', 'alice'), 'hyper_snapshots')

    def test_escrow(self):
        self.create('escrow')
        with sqlite3.connect(self.root / 'escrow') as db:
            db.execute('CREATE TABLE hyper_accounts(name TEXT PRIMARY KEY,token TEXT,idx TEXT,units TEXT,coverage TEXT)')
            db.execute("INSERT INTO hyper_accounts VALUES('alice','t','150','0','complete')")
        old = wallet(*self.args, 'hyper-show', 'alice')
        self.assertNotEqual(old.returncode, 0)
        self.assertIn(b'Run hyper-sync first', old.stderr)
        entry = dict(coin='HYPE', token=150, total='0.00006')
        other = dict(coin='USDC', token=0, total='7')
        for balance, escrow, units, held in [
                (None, dict(evmEscrows=[other, entry]), '0', '6000'),
                (self.balance, dict(evmEscrows=[entry]), '100000000012345677', '6000'),
                (self.balance, dict(evmEscrows=[other]), '100000000012345677', '0'),
                (self.balance, {}, '100000000012345677', '0')]:
            with self.subTest(balance=balance, escrow=escrow):
                self.balance, self.escrow = balance, escrow
                report = self.sync()
                self.assertEqual(report.returncode, 0, report.stderr)
                self.assertIn(f'Available (10^-8 HYPE): {units}\n'.encode(), report.stdout)
                line = b'In escrow until the account is activated (10^-8 HYPE): 6000\n'
                self.assertEqual(line in report.stdout, held != '0')
                self.assertEqual(wallet(*self.args, 'hyper-show', 'alice').stdout, report.stdout)
                shown = json.loads(view(*self.args, 'hyper-show', 'alice').stdout)['result']
                self.assertEqual((shown['available'], shown['escrow']), (units, held))
                refused = self.prepare('1000000000.12345678')
                self.assertNotEqual(refused.returncode, 0)
                self.assertIn(b'insufficient available HYPE', refused.stderr)
                self.assertEqual(b'holds 6000 (10^-8 HYPE) in escrow' in refused.stderr, held != '0')
        for bad in [None, {}, [entry, entry], [dict(entry, token=2)], [dict(entry, coin='USDC')],
                    [dict(entry, total=1)], [dict(entry, total='1e6')], [dict(coin='HYPE', token=150)]]:
            with self.subTest(bad=bad):
                self.escrow = dict(evmEscrows=bad)
                for result in (self.sync(), self.prepare('1')):
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(b'Invalid HYPE escrow', result.stderr)
        self.assertEqual(wallet(*self.args, 'hyper-show', 'alice').stdout, report.stdout)

    def test_ledger_window(self):
        self.create('window')
        self.rows = [dict(time=1, delta=dict(type='deposit'))] * 2000
        self.assertIn(b'history: incomplete', self.sync().stdout)
        self.rows.pop()
        self.assertIn(b'history: complete', self.sync().stdout)

    def test_partial_and_invalid(self):
        self.create('partial')
        report = self.sync('1001')
        self.assertIn(b'history: incomplete', report.stdout, report.stderr)
        self.action = MAINNET_ACTION
        self.assertNotEqual(self.sync().returncode, 0)
        self.action = ACTION
        self.scale = 6
        self.assertNotEqual(self.sync().returncode, 0)
        self.scale = 8
        original = self.balance
        for bad in [dict(token=2), dict(total='1e6'), dict(total='0'), dict(hold='0.000000001')]:
            self.balance = dict(original, **bad)
            self.assertNotEqual(self.sync().returncode, 0)
        self.assertEqual(wallet(*self.args, 'hyper-show', 'alice').stdout, report.stdout)
        self.balance = None
        self.assertIn(b'HYPE): 0', self.sync().stdout)
