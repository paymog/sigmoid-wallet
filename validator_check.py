import base64
from concurrent.futures import ThreadPoolExecutor
from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
from pathlib import Path
import socket
import sqlite3
import subprocess
import tempfile
from threading import Thread
import time
import unittest

from solders.transaction import Transaction
from check import BINARY, invoke
from sol_check import DEV, SOL
from test_wallet import wallet
from test_results import view, without_previews
from test_spl import MINT, OWNER, PAYER, PROGRAM, ata, durable, nonce_args, packet
from solders.hash import Hash
from solders.keypair import Keypair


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
        accounts = []

        def preload(key, data):
            path = self.root / (str(key) + '.json')
            account = dict(lamports=10000000, owner=str(PROGRAM), executable=False, rentEpoch=0,
                           data=[base64.b64encode(data).decode(), 'base64'], space=len(data))
            path.write_text(json.dumps(dict(pubkey=str(key), account=account)))
            accounts.extend(['--account', str(key), str(path)])

        preload(MINT, bytes(36) + (1000000).to_bytes(8, 'little') + bytes([9, 1]) + bytes(36))
        for owner, balance in ((PAYER, 1000000), (OWNER, 0)):
            preload(ata(owner), bytes(MINT) + bytes(owner) + balance.to_bytes(8, 'little') +
                    bytes(36) + bytes([1]) + bytes(56))
        self.node = subprocess.Popen(['solana-test-validator', '--quiet', '--bind-address', '127.0.0.1',
            '--gossip-host', '127.0.0.1', '--rpc-port', str(self.node_port), '--faucet-port', str(port()),
            '--mint', SOL.split(':')[3], *accounts, '--ledger', str(self.root / 'ledger')], cwd=tmp.name)
        self.addCleanup(self.node.wait, 30)
        self.addCleanup(self.node.terminate)
        self.until(lambda: self.rpc('getHealth') == 'ok')
        self.assertNotEqual(self.rpc('getGenesisHash'), DEV)
        self.until(lambda: self.rpc('getSlot', {'commitment': 'finalized'}) > 0)
        self.sends = []
        self.requests = []
        self.fault = None
        self.nonce_reply = None
        owner = self

        class Bridge(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_POST(self):
                req = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
                method = req['method']
                owner.requests.append((method, req['params']))
                # The isolated validator generates a fresh genesis. Only the fixture supplies the devnet identity.
                if method == 'sendTransaction' and owner.fault == 'dropped':
                    return
                if method == 'getGenesisHash':
                    reply = dict(result=DEV)
                else:
                    conn = HTTPConnection('127.0.0.1', owner.node_port, timeout=5)
                    try:
                        conn.request('POST', '/', json.dumps(req), {'Content-Type': 'application/json'})
                        reply = json.load(conn.getresponse())
                    finally:
                        conn.close()
                if method == 'getAccountInfo':
                    owner.nonce_request = req['params']
                    if owner.nonce_reply is not None:
                        reply['result'] = owner.nonce_reply
                if method == 'getMultipleAccounts' and owner.fault == 'scale':
                    reply['result']['value'][0]['data']['parsed']['info']['decimals'] = 8
                if method == 'getMultipleAccounts' and owner.fault == 'owner':
                    reply['result']['value'][2]['data']['parsed']['info']['owner'] = str(PAYER)
                if method == 'isBlockhashValid' and owner.fault == 'invalid':
                    reply['result']['value'] = False
                if method == 'simulateTransaction' and owner.fault == 'simulation':
                    reply['result']['value']['err'] = 'AccountNotFound'
                if method == 'getSignatureStatuses' and owner.fault == 'pruned':
                    reply['result']['value'] = [None]
                if method == 'getSignatureStatuses' and owner.fault == 'pending':
                    reply['result']['value'] = [dict(err='InstructionError', confirmationStatus='confirmed')]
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
                     '2000000', '5002', block, '--compute-unit-limit', '200000', '--compute-unit-price', '6')
        signed = invoke(['sol', 'sign', '--network', 'devnet', '--blockhash', block], tx.encode())
        self.assertEqual(signed.returncode, 0, signed.stderr)
        return signed.stdout, int(report[2].split()[-1])

    def submit(self, plan, data):
        return subprocess.run([BINARY.with_name('sigmoid-wallet'), '--db', self.db, 'sol-submit', plan, self.port],
                              input=data, capture_output=True, timeout=20)

    def preview(self, plan):
        saved = without_previews(self.db)
        report = json.loads(self.ok('sol-preview', plan, self.port))
        self.assertEqual(without_previews(self.db), saved)
        self.assertEqual(report['status'], 'complete', report)
        self.assertEqual(report['missing'], [])
        self.assertEqual(report['plan'], plan)
        self.assertEqual(report['point']['kind'], 'slot')
        return report

    def compare(self, report, sig):
        receipt = self.rpc('getTransaction', sig, {'commitment': 'finalized', 'encoding': 'json'})
        meta = receipt['meta']
        self.assertIsNone(meta['err'])
        self.assertEqual(report['fee'], {'max': str(meta['fee'])})
        self.assertLessEqual(int(report['point']['id']), receipt['slot'])
        keys = receipt['transaction']['message']['accountKeys']
        payer = keys[0]
        expected = {(payer, None): (meta['preBalances'][0], meta['postBalances'][0] + meta['fee'])}
        if meta['postTokenBalances']:
            before = {r['accountIndex']: int(r['uiTokenAmount']['amount']) for r in meta['preTokenBalances']}
            for row in meta['postTokenBalances']:
                expected[row['owner'], row['mint']] = (before.get(row['accountIndex'], 0),
                                                       int(row['uiTokenAmount']['amount']))
        else:
            writable = len(keys) - receipt['transaction']['message']['header']['numReadonlyUnsignedAccounts']
            for i in range(1, writable):
                expected[keys[i], None] = (meta['preBalances'][i], meta['postBalances'][i])
        for change in report['changes']:
            a, b = expected.pop((change['account'], change['asset']['id']))
            self.assertEqual(change['role'], 'sender' if change['account'] == payer else 'recipient')
            self.assertEqual((change['before'], change['after'], change['delta']), (str(a), str(b), str(b-a)))
        self.assertFalse(expected)

    def test_nonce(self):
        payer = SOL.split(':')[3]
        funder, nonce = Keypair(), Keypair()
        account = str(nonce.pubkey())
        for name, key in [('funder', funder), ('nonce', nonce)]:
            (self.root / f'{name}.json').write_text(json.dumps(list(bytes(key))))
        self.rpc('requestAirdrop', str(funder.pubkey()), 1_000_000_000)
        self.until(lambda: self.rpc('getBalance', str(funder.pubkey()), {'commitment': 'finalized'})['value'] > 0)
        subprocess.run(['solana', '--url', f'http://127.0.0.1:{self.node_port}', '--keypair', 'funder.json',
                        'create-nonce-account', 'nonce.json', '0.01', '--nonce-authority', payer],
                       cwd=self.root, check=True, timeout=60, capture_output=True)
        options = dict(commitment='finalized', encoding='base64')
        self.until(lambda: self.rpc('getAccountInfo', account, options)['value'])
        original = self.rpc('getAccountInfo', account, options)['value']
        data = base64.b64decode(original['data'][0])
        value = str(Hash.from_bytes(data[40:72]))
        fee = str(int.from_bytes(data[72:], 'little'))
        rent = self.rpc('getMinimumBalanceForRentExemption', 80, {'commitment': 'finalized'})
        args = ('--db', self.db)
        cmd = ('sol-nonce', 'payer', self.port, 'work', account)
        show = ('sol-nonce-show', 'payer', 'work')
        result = self.ok(*cmd)
        self.assertIn('Authority (payer): ' + payer, result)
        self.assertIn('Observed nonce: ' + value, result)
        self.assertEqual(self.ok(*show), result)
        saved = json.loads(view(*args, *show).stdout)['result']
        self.assertEqual((saved['account'], saved['authority'], saved['payer']), (account, payer, payer))
        self.assertEqual(saved['observation'], dict(nonce=value, lamports_per_signature=fee))
        self.assertGreater(int(saved['refreshed_at']), 0)
        slot = int(saved['slot'])
        self.assertGreater(slot, 0)
        self.assertEqual(self.nonce_request, [account, options])
        self.ok('import', 'duplicate', SOL)

        def refused(*command):
            p = wallet(*args, *command)
            self.assertNotEqual(p.returncode, 0, p)
            self.assertEqual(json.loads(view(*args, *show).stdout)['result'], saved)

        refused('sol-nonce', 'payer', str(self.node_port), 'work', account)  # real, different genesis
        refused('sol-nonce', 'payer', str(port()), 'work', account)
        refused('sol-nonce', 'payer', self.port, 'other', account)
        refused('sol-nonce', 'duplicate', self.port, 'work', account)

        def observation(at, raw=data, **fields):
            row = dict(original, data=[base64.b64encode(raw).decode(), 'base64'], **fields)
            self.nonce_reply = dict(context=dict(slot=at), value=row)

        for bad in (bytes(4) + data[4:], data[:4] + bytes(4) + data[8:], data[:-1], data + b'x',
                    data[:8] + bytes(funder.pubkey()) + data[40:], data[:8] + data[40:72] + data[8:40] + data[72:]):
            observation(slot + 1, bad)
            refused(*cmd)
        for fields in (dict(owner=str(PROGRAM)), dict(executable=True), dict(lamports=rent - 1)):
            observation(slot + 1, **fields)
            refused(*cmd)
        changed = data[:40] + bytes(32) + bytes([255]) * 8
        for at in (slot, slot - 1):
            observation(at, changed)
            refused(*cmd)
        insert = 'INSERT INTO sol_nonce_reservations VALUES(?,?,?,?)'
        with sqlite3.connect(self.db) as db:
            db.execute(insert, ('devnet', account, value, 'first'))
        with sqlite3.connect(self.db) as db, self.assertRaises(sqlite3.IntegrityError):
            db.execute(insert, ('devnet', account, value, 'second'))
        observation(2**64 - 1, changed, lamports=rent)
        refused(*cmd)
        with sqlite3.connect(self.db) as db:
            self.assertEqual(db.execute('SELECT plan FROM sol_nonce_reservations').fetchall(), [('first',)])
            self.assertEqual(db.execute('SELECT count(*) FROM sol_nonces').fetchone(), (1,))
            db.execute('DELETE FROM sol_nonce_reservations')
        self.ok(*cmd)
        saved = json.loads(view(*args, *show).stdout)['result']
        self.assertEqual(saved['slot'], str(2**64 - 1))
        self.assertEqual(saved['observation'], dict(nonce='1' * 32, lamports_per_signature=str(2**64 - 1)))
        observation(2**64 - 2)
        refused(*cmd)

        # Keep the synthetic maximum-slot snapshot isolated from real preparations.
        self.nonce_reply = None
        self.db = str(self.root / 'payments')
        args = ('--db', self.db)
        for profile in ('payer', 'duplicate'):
            self.ok('import', profile, SOL)
            self.ok('sol-sync', profile, self.port, '10')
        self.ok(*cmd)
        self.ok('sol-token', 'payer', self.port, 'coin', str(MINT), str(ata(PAYER)))
        native = ('sol-prepare', 'payer', self.port)
        token_cmd = ('sol-token-prepare', 'payer', self.port)
        settings = ('5002', 'nonce:work', '--compute-unit-limit', '200000', '--compute-unit-price', '6')
        pay = (str(OWNER), '2000000', *settings)
        for command in [(*native, 'batch', '--batch', 'unused', *settings),
                        ('sol-prepare', 'duplicate', self.port, 'foreign', *pay),
                        ('sol-prepare', 'payer', str(self.node_port), 'wrong', *pay),
                        (*native, 'program', str(PROGRAM), *pay[1:]),
                        (*token_cmd, 'program', 'coin', str(PROGRAM), '1', *settings)]:
            result = wallet(*args, *command)
            self.assertNotEqual(result.returncode, 0, command)
            if 'program' in command:
                self.assertIn(b'non-executable', result.stderr)
        registered = json.loads(view(*args, *show).stdout)['result']
        observation(int(registered['slot']) - 1)
        stale_prepare = wallet(*args, *native, 'behind', *pay)
        self.assertIn(b'Stale or inconsistent finalized nonce', stale_prepare.stderr)
        self.assertEqual(json.loads(view(*args, *show).stdout)['result'], registered)
        self.nonce_reply = None
        with ThreadPoolExecutor(2) as pool:
            results = list(pool.map(lambda plan: wallet(*args, *native, plan, *pay), ['one', 'two']))
        self.assertEqual(sum(p.returncode == 0 for p in results), 1, results)
        self.assertIn(b'already reserved', next(p.stderr for p in results if p.returncode))
        with sqlite3.connect(self.db) as db:
            [(winner,)] = db.execute('SELECT id FROM sol_plans').fetchall()
            self.assertEqual(db.execute('SELECT plan FROM sol_nonce_reservations').fetchall(), [(winner,)])
        self.ok('sol-nonce-release', winner)
        self.assertNotEqual(self.submit(winner, b'').returncode, 0)

        def finalized(sig):
            self.until(lambda: (self.rpc('getSignatureStatuses', [sig])['value'][0] or {}).get('confirmationStatus') == 'finalized')

        def saved_result(command, name):
            return json.loads(view(*args, command, name).stdout)['result']

        stale, expiry = self.prepare('stale')
        for token, amount in [(False, 2_000_000), (True, 42)]:
            block = Hash.from_string(value)
            plan = 'token' if token else 'native'
            command = (*token_cmd, plan, 'coin', str(OWNER), str(amount), *settings) if token else (*native, plan, *pay)
            self.requests.clear()
            prepared = wallet(*args, *command)
            self.assertEqual(prepared.returncode, 0, prepared.stderr)
            self.assertIn(f'devnet with --nonce {account} --nonce-value {value}'.encode(), prepared.stderr)
            unsigned = prepared.stdout.strip()
            self.assertEqual(unsigned, durable(nonce.pubkey(), block, token=token, budget=2, amount=amount))
            [sim] = [params for method, params in self.requests if method == 'simulateTransaction']
            self.assertFalse(sim[1]['replaceRecentBlockhash'])
            self.assertEqual(sim[0], unsigned.decode().split(':')[-1])
            export = saved_result('plan', plan)
            self.assertEqual(export['payload'], unsigned.decode())
            self.assertEqual(export['signer']['sign'][5:9], ['--nonce', account, '--nonce-value', value])
            self.assertIn(b'command line', view(*args, 'review', plan).stdout)
            signed = invoke(nonce_args(account, block), unsigned)
            self.assertEqual(signed.returncode, 0, signed.stderr)
            tx = Transaction.from_bytes(base64.b64decode(signed.stdout))
            tx.verify()
            sig = str(tx.signatures[0])
            changed = bytearray(bytes(tx))
            changed[-1] ^= 1
            self.assertNotEqual(self.submit(plan, base64.b64encode(changed)).returncode, 0)
            if not token:
                # One expiration wait tests both modes with the same finalized bank.
                self.until(lambda: self.rpc('getBlockHeight', {'commitment': 'finalized'}) > expiry, 180)
                expired = json.loads(self.ok('sol-preview', 'stale', self.port))
                self.assertEqual(expired['status'], 'unavailable')
                self.assertIn('blockhash', expired['reason'])
                self.assertEqual(expired['changes'], [])
                self.assertTrue(self.submit('stale', stale).stdout.endswith(b' expired\n'))
                self.assertTrue(self.ok('sol-status', 'stale', self.port).endswith(' expired'))
                self.assertTrue(self.submit('stale', stale).stdout.endswith(b' expired\n'))
                self.assertEqual(len(self.sends), 0)
            if token:
                # The preceding value and the current one can both be reported by lagging nodes.
                pinned = int(json.loads(view(*args, *show).stdout)['result']['slot'])
                self.until(lambda: self.rpc('getSlot', {'commitment':'finalized'}) > pinned)
                self.ok(*cmd)
                for old_slot, old_account in [(pinned - 1, original), (pinned, current)]:
                    self.nonce_reply = dict(context=dict(slot=old_slot), value=old_account)
                    behind = self.submit(plan, signed.stdout)
                    self.assertIn(b'node is behind', behind.stdout, behind.stderr)
                    self.assertIn('node is behind', saved_result('outcome', plan)['detail'])
                    with sqlite3.connect(self.db) as db:
                        self.assertEqual(db.execute('SELECT plan,nonce FROM sol_nonce_reservations').fetchall(), [(plan,value)])
                self.assertFalse(any(method == 'sendTransaction' for method, _ in self.requests))
                self.nonce_reply = None
                self.fault = 'dropped'
                self.assertNotEqual(self.submit(plan, signed.stdout).returncode, 0)
                self.assertEqual(self.ok('sol-status', plan, self.port), sig + ' missing')
                self.assertEqual(saved_result('outcome', plan)['actions'], ['retry'])
                sent = [params[0] for method, params in self.requests if method == 'sendTransaction']
                self.assertEqual(sent, [signed.stdout.decode().strip()])
                self.fault = None
            self.requests.clear()
            result = self.submit(plan, signed.stdout)
            self.assertEqual(result.returncode == 0, token, result.stderr)  # first send loses its reply
            self.assertEqual(self.sends[-1]['result'], sig)
            sent = [params[0] for method, params in self.requests if method == 'sendTransaction']
            self.assertEqual(sent, [signed.stdout.decode().strip()])
            self.assertEqual([method for method, _ in self.requests][:3], ['getGenesisHash', 'getAccountInfo', 'getSignatureStatuses'])
            self.assertTrue(self.requests[2][1][1]['searchTransactionHistory'])
            self.assertFalse({'getBlockHeight','isBlockhashValid'} & {method for method, _ in self.requests})
            self.assertNotEqual(wallet(*args, 'sol-nonce-release', plan).returncode, 0)
            self.fault = 'pending'
            self.assertEqual(self.ok('sol-status', plan, self.port), sig + ' failed')
            with sqlite3.connect(self.db) as db:
                self.assertEqual(db.execute('SELECT nonce FROM sol_nonce_reservations WHERE plan=?', (plan,)).fetchone(), (value,))
            self.fault = None
            finalized(sig)
            retry = self.submit(plan, signed.stdout)
            self.assertEqual(retry.stdout.decode().strip(), sig + ' finalized', retry.stderr)
            self.assertEqual(len(self.sends), 2 if token else 1)
            self.assertEqual(saved_result('outcome', plan)['outcome'], 'finalized')
            receipt = self.rpc('getTransaction', sig, {'commitment': 'finalized', 'encoding': 'json'})['meta']
            self.assertIsNone(receipt['err'])
            self.assertEqual(receipt['fee'], 5002)
            self.assertEqual(receipt['preBalances'][0] - receipt['postBalances'][0], 5002 + (0 if token else amount))
            if token:
                for owner, balance in [(PAYER, '999958'), (OWNER, '42')]:
                    result = self.rpc('getTokenAccountBalance', str(ata(owner)), {'commitment': 'finalized'})
                    self.assertEqual(result['value']['amount'], balance)
            else:
                self.assertEqual(self.rpc('getBalance', str(OWNER), {'commitment': 'finalized'})['value'], amount)
            current = self.rpc('getAccountInfo', account, options)['value']
            value = str(Hash.from_bytes(base64.b64decode(current['data'][0])[40:72]))
            self.assertNotEqual(str(block), value)
            self.assertIn('Observed nonce: ' + value, self.ok(*show))

        # Absent, closed, reassigned and reauthorized accounts block sending but do not prove consumption.
        raw = base64.b64decode(current['data'][0])
        # Another signed transfer wins. A node with no history must not invite a second payment.
        first = self.ok(*native, 'loser', *pay).encode()
        loser = invoke(nonce_args(account, value), first)
        self.assertEqual(loser.returncode, 0, loser.stderr)
        observed_slot = self.rpc('getSlot', {'commitment':'finalized'})
        for problem in ('gone', 'closed', 'owner', 'authority'):
            if problem == 'gone':
                self.nonce_reply = dict(context=dict(slot=observed_slot), value=None)
            elif problem == 'closed':
                observation(observed_slot, bytes(80))
            elif problem == 'owner':
                observation(observed_slot, raw, owner=str(PROGRAM))
            else:
                observation(observed_slot, raw[:8] + bytes(funder.pubkey()) + raw[40:])
            denied = self.submit('loser', loser.stdout)
            self.assertIn(b'nonce-blocked', denied.stdout, denied.stderr)
            self.assertIn('reservation remains', saved_result('outcome', 'loser')['detail'])
            with sqlite3.connect(self.db) as db:
                self.assertEqual(db.execute('SELECT plan FROM sol_nonce_reservations').fetchall(), [('loser',)])
        self.nonce_reply = None
        self.assertTrue(self.ok('sol-status', 'loser', self.port).endswith(' missing'))
        self.assertEqual(len(self.sends), 2)
        other = invoke(nonce_args(account, value), durable(nonce.pubkey(), Hash.from_string(value), amount=2000001))
        finalized(self.rpc('sendTransaction', other.stdout.decode().strip(), {'encoding':'base64'}))
        self.fault = 'pruned'
        result = self.submit('loser', loser.stdout)
        self.assertIn(b'nonce-unavailable', result.stdout, result.stderr)
        self.assertIn(b'another node', result.stdout)
        outcome = saved_result('outcome', 'loser')
        self.assertEqual((outcome['outcome'], outcome['actions']), ('uncertain', []))
        self.assertIn('another node', outcome['detail'])
        self.nonce_reply = dict(context=dict(slot=self.rpc('getSlot', {'commitment':'finalized'})), value=current)
        self.assertIn(b'nonce-unavailable', self.submit('loser', loser.stdout).stdout)
        self.assertEqual(len(self.sends), 2)
        self.nonce_reply = self.fault = None

        # Drain one token after simulation, then let the validator execute the now-unfunded payment.
        value = json.loads(view(*args, *show).stdout)['result']['observation']['nonce']
        full = self.ok(*token_cmd, 'fails', 'coin', str(OWNER), '999958', *settings)
        fail = invoke(nonce_args(account, value), full.encode())
        recent = self.rpc('getLatestBlockhash', {'commitment':'finalized'})['value']['blockhash']
        drain = invoke(['sol','sign','--network','devnet','--blockhash',recent], packet(amount=1, block=Hash.from_string(recent)))
        finalized(self.rpc('sendTransaction', drain.stdout.decode().strip(), {'encoding':'base64'}))
        sig = self.rpc('sendTransaction', fail.stdout.decode().strip(), {'encoding':'base64', 'skipPreflight':True})
        finalized(sig)
        receipt = self.rpc('getTransaction', sig, {'commitment':'finalized','encoding':'json'})['meta']
        self.assertTrue(receipt['err'])
        self.assertEqual(receipt['fee'],5002)
        self.fault = 'pruned'
        self.assertIn(b'nonce-unavailable', self.submit('fails',fail.stdout).stdout)
        self.fault = None
        self.assertEqual(self.ok('sol-status','fails',self.port),sig + ' failed')
        self.assertNotIn('Observed nonce: ' + value, self.ok(*show))
        self.assertEqual(len(self.sends), 2)

    def test_spl(self):
        track = ('sol-token', 'payer', self.port, 'coin', str(MINT), str(ata(PAYER)))
        self.assertIn('base units: 1000000', self.ok(*track))
        block = self.ok('sol-sync', 'payer', self.port, '10').splitlines()[1].split()[-1]
        prepare = ('sol-token-prepare', 'payer', self.port, 'rent', 'coin', str(OWNER))
        for amount, cap in [('0', '5000'), ('1000001', '5000'), ('42', '4999')]:
            self.assertNotEqual(wallet('--db', self.db, *prepare, amount, cap, block).returncode, 0)
        expected = packet(amount=42, block=Hash.from_string(block))
        simulation = self.rpc('simulateTransaction', expected[4:].decode(),
                              {'encoding': 'base64', 'commitment': 'finalized', 'sigVerify': False})
        self.assertIsNone(simulation['value']['err'], simulation)
        raw = self.ok(*prepare, '42', '5000', block).encode()
        self.assertEqual(raw, expected)
        preview = self.preview('rent')
        signed = invoke(['sol', 'sign', '--network', 'devnet', '--blockhash', block], raw)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        tx = Transaction.from_bytes(base64.b64decode(signed.stdout))
        tx.verify()
        wrong = Keypair.from_seed(bytes(32)).sign_message(bytes(tx.message))
        bad = Transaction.populate(tx.message, [wrong])
        self.assertNotEqual(self.submit('rent', base64.b64encode(bytes(bad))).returncode, 0)
        for self.fault in ('scale', 'owner', 'simulation'):
            self.assertNotEqual(self.submit('rent', signed.stdout).returncode, 0)
        self.assertFalse(self.sends)
        self.fault = None
        sig = str(tx.signatures[0])
        self.assertNotEqual(self.submit('rent', signed.stdout).returncode, 0)
        self.assertEqual(self.sends[0]['result'], sig)
        self.until(lambda: (self.rpc('getSignatureStatuses', [sig])['value'][0] or {}).get('confirmationStatus') == 'finalized')
        self.assertEqual(self.ok('sol-status', 'rent', self.port), sig + ' finalized')
        receipt = self.rpc('getTransaction', sig, {'commitment': 'finalized', 'encoding': 'json'})
        self.assertIsNone(receipt['meta']['err'])
        self.assertEqual(receipt['meta']['fee'], 5000)
        self.compare(preview, sig)
        for owner, units in ((PAYER, '999958'), (OWNER, '42')):
            result = self.rpc('getTokenAccountBalance', str(ata(owner)), {'commitment': 'finalized'})
            self.assertEqual(result['value']['amount'], units)
        self.assertIn('base units: 999958', self.ok(*track))
        self.assertEqual(len(self.sends), 1)

        new_owner = Keypair.from_seed(bytes([11]) * 32).pubkey()
        block = self.ok('sol-sync', 'payer', self.port, '10').splitlines()[1].split()[-1]
        tx = self.ok('sol-token-prepare', 'payer', self.port, 'first', 'coin', str(new_owner), '7', '2044280', block)
        preview = self.preview('first')
        signed = invoke(['sol', 'sign', '--network', 'devnet', '--blockhash', block], tx.encode())
        self.assertEqual(signed.returncode, 0, signed.stderr)
        submitted = self.submit('first', signed.stdout)
        self.assertEqual(submitted.returncode, 0, submitted.stderr)
        self.until(lambda: self.rpc('getTokenAccountBalance', str(ata(new_owner)), {'commitment': 'finalized'})['value']['amount'] == '7')
        self.compare(preview, submitted.stdout.decode().split()[0])

    def test_batch(self):
        block = self.ok('sol-sync', 'payer', self.port, '10').splitlines()[1].split()[-1]
        keys = [Keypair().pubkey(), Keypair().pubkey()]
        csv = self.root / 'payments.csv'
        csv.write_text(f'address,amount,reference\n{keys[0]},0.002,a\n{keys[1]},0.003,b\n{keys[0]},0.002,c\n')
        packet = self.ok('sol-prepare', 'payer', self.port, 'batch', '--batch', str(csv), '5002', block,
                         '--compute-unit-limit', '200000', '--compute-unit-price', '6')
        preview = self.preview('batch')
        self.assertEqual({c['account']: c['delta'] for c in preview['changes']},
                         {str(PAYER): '-7000000', str(keys[0]): '4000000', str(keys[1]): '3000000'})
        signed = invoke(['sol', 'sign', '--network', 'devnet', '--blockhash', block], packet.encode())
        self.assertEqual(signed.returncode, 0, signed.stderr)
        tx = Transaction.from_bytes(base64.b64decode(signed.stdout))
        tx.verify()
        signature = str(tx.signatures[0])
        self.assertNotEqual(self.submit('batch', signed.stdout).returncode, 0)  # bridge drops the first reply
        self.assertEqual(self.sends[0]['result'], signature)
        self.until(lambda: (self.rpc('getSignatureStatuses', [signature])['value'][0] or {}).get('confirmationStatus') == 'finalized')
        self.assertEqual(self.ok('sol-status', 'batch', self.port), signature + ' finalized')
        self.assertEqual(self.submit('batch', signed.stdout).stdout.decode().strip(), signature + ' finalized')
        self.assertEqual(len(self.sends), 1)
        self.compare(preview, signature)
        for key, value in zip(keys, [4000000, 3000000]):
            self.assertEqual(self.rpc('getBalance', str(key), {'commitment': 'finalized'})['value'], value)
        receipt = json.loads(self.ok('reconcile', 'batch'))['result']
        self.assertEqual([(r['reference'], r['state']) for r in receipt['rows']],
                         [(label, 'finalized') for label in 'abc'])

    def test_lifecycle(self):
        signed, _ = self.prepare('rent')
        with sqlite3.connect(self.db) as db:
            db.execute('ALTER TABLE sol_plans DROP COLUMN nonce_account')
        preview = self.preview('rent')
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
        self.fault = 'invalid'
        blocked = self.submit('rent', signed)
        self.assertIn(b'Invalid Solana blockhash', blocked.stderr)
        self.assertEqual(self.ok('sol-status', 'rent', self.port), sig + ' missing')
        self.assertFalse(self.sends)
        self.fault = None
        self.assertNotEqual(self.submit('rent', signed).returncode, 0)
        self.assertEqual(self.sends[0]['result'], sig)
        self.until(lambda: (self.rpc('getSignatureStatuses', [sig])['value'][0] or {}).get('confirmationStatus') == 'finalized')
        self.assertEqual(self.ok('sol-status', 'rent', self.port), sig + ' finalized')
        self.assertEqual(self.submit('rent', signed).stdout.decode().strip(), sig + ' finalized')
        self.compare(preview, sig)
        self.assertEqual(len(self.sends), 1)
        with self.assertRaises(KeyError):
            self.rpc('sendTransaction', base64.b64encode(changed).decode(), {'encoding': 'base64'})
        self.db = str(self.root / 'restored')
        self.ok('import', 'payer', SOL)
        self.assertIn(sig + ' ok', self.ok('sol-sync', 'payer', self.port, '10'))
