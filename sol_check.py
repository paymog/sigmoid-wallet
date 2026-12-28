import base64
import json
import sqlite3
import subprocess
from http.server import HTTPServer
from pathlib import Path
import tempfile
from threading import Thread
import unittest

from solders.compute_budget import set_compute_unit_limit, set_compute_unit_price
from solders.hash import Hash
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import transfer, TransferParams
from solders.transaction import Transaction
from test_sol import check_cost
from test_spl import MINT, OWNER, PAYER, PROGRAM, ata, packet
from check import BINARY, check_substitution, command, invoke
from solders.signature import Signature

from evm_check import Replay
from test_profiles import SOL
from test_results import check_bad_caps, check_fee_cap, check_payment_time, check_refresh, stored_preview, view, without_previews
from test_wallet import wallet
from test_mcp import agent, compare_preview, prepared

DEV = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG'
MAIN = '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d'
BLOCK = str(Hash.from_bytes(bytes(range(32))))
SIGS = [str(Signature.from_bytes(bytes([n]) * 64)) for n in (1, 2)]


class Solana(unittest.TestCase):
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
        self.genesis = DEV
        self.first = 0
        self.balance = 2**64 - 1
        self.slot = 50
        self.fee = 5000
        self.block = BLOCK
        self.height = 190
        self.valid = True
        self.simulation = {'err': None}
        self.signatures = [dict(signature=sig, slot=50-i, confirmationStatus='finalized',
                                err='AccountNotFound' if i else None) for i, sig in enumerate(SIGS)]

    def respond(self, method, args):
        if method == 'getSignaturesForAddress':
            return self.signatures[:args[1]['limit']]
        return {'getGenesisHash': self.genesis, 'getFirstAvailableBlock': self.first,
                'getBlockHeight': self.height, 'isBlockhashValid': dict(value=self.valid),
                'getFeeForMessage': dict(value=self.fee), 'simulateTransaction': dict(value=self.simulation),
                'getBalance': dict(context=dict(slot=self.slot), value=self.balance),
                'getLatestBlockhash': dict(context=dict(slot=50), value=dict(blockhash=self.block,
                    lastValidBlockHeight=190))}[method]

    def create(self, name, profile=SOL):
        self.args = ('--db', str(self.root / name))
        result = wallet(*self.args, 'import', 'payer', profile)
        self.assertEqual(result.returncode, 0, result.stderr)

    def sync(self, limit='3'):
        return wallet(*self.args, 'sol-sync', 'payer', self.port, limit)

    def test_refresh_time(self):
        self.create('refresh')
        check_refresh(self.args, self.sync, ('sol-show', 'payer'), 'sol_accounts')

    def test_tokens(self):
        self.create('tokens')
        program = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA'
        owner = SOL.split(':')[3]
        mint, account, other, second = [str(Pubkey.from_bytes(bytes([i])*32)) for i in range(1, 5)]
        scale, units = 0, 2**64 - 1
        actual = owner

        def respond(method, args):
            if method != 'getMultipleAccounts':
                return self.respond(method, args)
            keys, config = args
            assert config == {'commitment': 'finalized', 'encoding': 'jsonParsed'}
            info = dict(mint=keys[0], owner=actual, state='initialized',
                        tokenAmount=dict(amount=str(units), decimals=scale))
            metadata = dict(isInitialized=True, decimals=scale)
            if symbol:
                metadata['symbol'] = symbol
            return dict(context=dict(slot=self.slot), value=[
                dict(owner=program, space=82, data=dict(parsed=dict(type='mint', info=metadata))),
                dict(owner=program, space=165, data=dict(parsed=dict(type='account', info=info)))])

        self.server.respond = respond

        def track(label='one', m=mint, a=account):
            return wallet(*self.args, 'sol-token', 'payer', self.port, label, m, a)

        symbol = 'USD'
        check_refresh(self.args, track, ('sol-token-show', 'payer', 'one'), 'spl')
        saved = track()
        self.slot = 51
        self.assertIn(f'devnet mint: {mint} account: {account} decimals: 0 base units: {units}'.encode(),
                      saved.stdout, saved.stderr)
        scale, units = 255, 0
        self.assertNotEqual(track('one', other, second).returncode, 0)
        self.assertIn(other.encode(), track('two', other, second).stdout)
        self.assertNotEqual(track().returncode, 0)
        symbol = None
        self.assertIn(b'decimals: 255 base units: 0', track('two', other, second).stdout)
        scale = 256
        self.assertNotEqual(track('bad', other, mint).returncode, 0)
        scale, units = 0, 2**64
        self.assertNotEqual(track().returncode, 0)
        units, actual = 10, other
        self.assertNotEqual(track().returncode, 0)
        actual, self.genesis = owner, MAIN
        self.assertNotEqual(track().returncode, 0)
        self.assertEqual(wallet(*self.args, 'sol-token-show', 'payer', 'one').stdout, saved.stdout)
        self.assertEqual(self.result('sol-token-show', 'payer', 'one')['slot'], '50')

    def test_restore(self):
        for net, self.genesis in [('mainnet', MAIN), ('devnet', DEV)]:
            for db in ('original', 'restore'):
                self.create(net + db, SOL.replace('devnet', net))
                result = self.sync()
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.decode().splitlines(), [f'Balance (lamports): {self.balance}',
                    f'Blockhash: {BLOCK}', 'Last valid block height: 190', 'Signature history: complete',
                    f'50 {SIGS[0]} ok', f'49 {SIGS[1]} failed'])
                self.assertEqual(wallet(*self.args, 'sol-show', 'payer').stdout, result.stdout)
        self.assertIn(('getSignaturesForAddress', [SOL.split(':')[3], {'commitment': 'finalized', 'limit': 3}]), self.server.calls)

    def reference(self, value):
        payer = Pubkey.from_string(SOL.split(':')[3])
        dest = Pubkey.from_bytes(bytes(range(1, 33)))
        ix = transfer(TransferParams(from_pubkey=payer, to_pubkey=dest, lamports=value))
        message = Message.new_with_blockhash([ix], payer, Hash.from_string(BLOCK))
        return str(dest), message, base64.b64encode(bytes(Transaction.new_unsigned(message)))

    def prepare(self, value, cap=5000, block=BLOCK):
        dest, _, _ = self.reference(1)
        return wallet(*self.args, 'sol-prepare', 'payer', self.port, 'rent', dest, str(value), str(cap), block)

    def payment(self, net):
        self.genesis = MAIN if net == 'mainnet' else DEV
        self.create(net, SOL.replace('devnet', net))
        self.assertEqual(self.sync().returncode, 0)
        value = 2**63 + 123
        dest, message, raw = self.reference(value)
        result = self.prepare(value)
        self.assertEqual(result.stdout.strip(), raw, result.stderr)
        self.assertIn(BLOCK.encode(), result.stderr)
        self.assertIn(('getFeeForMessage', [base64.b64encode(bytes(message)).decode(), {'commitment': 'finalized'}]), self.server.calls)
        self.assertIn(('simulateTransaction', [raw.decode(), dict(encoding='base64', sigVerify=False,
            replaceRecentBlockhash=False, commitment='finalized')]), self.server.calls)
        args = ['sol', 'sign', '--network', net, '--blockhash', BLOCK]
        check_substitution(self, args, raw, self.reference(value-1)[2])
        self.assertNotEqual(command(['sol', 'review', *args[2:-1], '1'*32], raw).returncode, 0)
        signed = invoke(args, raw)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        self.assertIn(f'{dest}  {value} lamports'.encode(), signed.stderr)
        tx = Transaction.from_bytes(base64.b64decode(signed.stdout))
        self.assertEqual(tx.message, message)
        tx.verify()
        return signed.stdout

    def batch(self, name, rows, priority=False, cap='5002'):
        csv = self.root / 'batch.csv'
        csv.write_bytes(('address,amount,reference\r\n' + ''.join(
            f'{dest},{amount},{label}\r\n' for dest, amount, label in rows)).encode())
        options = ['--compute-unit-limit', '200000', '--compute-unit-price', '6'] if priority else []
        return wallet(*self.args, 'sol-prepare', 'payer', self.port, name, '--batch', str(csv), cap, BLOCK, *options)

    def test_batches(self):
        self.create('batches')
        self.assertEqual(self.sync().returncode, 0)
        keys = [Pubkey.from_bytes(bytes([i])*32) for i in range(22, 0, -1)]
        for name, dests, priced in [('one', keys[:1], False), ('several', keys[:4], True),
                                    ('repeat', [keys[1], keys[0], keys[1]], False),
                                    ('maximum', keys[:21], False), ('priced', keys[:20], True),
                                    ('shared', keys[:1]*60, False), ('priced-shared', keys[:1]*57, True)]:
            with self.subTest(name=name):
                amounts = [1000000 + i % 2 for i in range(len(dests))]
                rows = [(key, f'0.{n:09d}', str(i)) for i, (key, n) in enumerate(zip(dests, amounts))]
                result = self.batch(name, rows, priced)
                self.assertEqual(result.returncode, 0, result.stderr)
                prefix = [set_compute_unit_limit(200000), set_compute_unit_price(6)] if priced else []
                transfers = [transfer(TransferParams(from_pubkey=PAYER, to_pubkey=key, lamports=n))
                             for key, n in zip(dests, amounts)]
                expected = Message.new_with_blockhash(prefix + transfers, PAYER, Hash.from_string(BLOCK))
                raw = base64.b64decode(result.stdout)
                self.assertEqual(raw, bytes(Transaction.new_unsigned(expected)))
                self.assertLessEqual(len(raw), 1232)
                actual = Transaction.from_bytes(raw).message
                self.assertEqual(actual.instructions, expected.instructions)
                self.assertEqual(len(actual.account_keys), 2 + len(set(dests)) + int(priced))
                saved = self.result('reconcile', name)
                self.assertEqual(saved, json.loads(wallet(*self.args, 'reconcile', name).stdout)['result'])
                self.assertEqual(saved['total'], str(sum(amounts)))
                self.assertEqual(saved['fee'], '5002' if priced else '5000')
                self.assertEqual(saved['rows'], [dict(row=str(i+2), address=str(key), lamports=str(n),
                    state='prepared', reference=str(i), instruction_index=str(i+len(prefix)))
                    for i, (key, n) in enumerate(zip(dests, amounts))])
                if name in ('repeat', 'maximum', 'shared'):
                    signed = invoke(['sol', 'sign', '--network', 'devnet', '--blockhash', BLOCK], result.stdout)
                    self.assertEqual(signed.returncode, 0, signed.stderr)
                    Transaction.from_bytes(base64.b64decode(signed.stdout)).verify()
                    lines = [f'{key}  {n} lamports' for key, n in zip(dests, amounts)]
                    self.assertIn('\n'.join(lines + [f'Total: {sum(amounts)} lamports']), signed.stderr.decode())
        with sqlite3.connect(self.args[1]) as db:
            db.execute("UPDATE batches SET csv=replace(csv,'0.001000001','0.001000002') WHERE plan='repeat'")
        self.assertNotEqual(view(*self.args, 'reconcile', 'repeat').returncode, 0)

    def test_batch_expiry(self):
        self.create('expiry')
        self.assertEqual(self.sync().returncode, 0)
        prepared = self.batch('expires', [(OWNER, '0.01', 'one'), (OWNER, '0.02', 'two')])
        self.assertEqual(prepared.returncode, 0, prepared.stderr)
        signed = invoke(['sol', 'sign', '--network', 'devnet', '--blockhash', BLOCK], prepared.stdout)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        self.height += 1
        self.server.respond = lambda method, args: (dict(value=[None]) if method == 'getSignatureStatuses'
                                                     else self.respond(method, args))
        cmd = [BINARY.with_name('sigmoid-wallet'), *self.args, 'sol-submit', 'expires', self.port]
        for _ in range(2):
            result = subprocess.run(cmd, input=signed.stdout, capture_output=True, timeout=15)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(result.stdout.endswith(b' expired\n'))
        self.assertEqual([r['state'] for r in self.result('reconcile', 'expires')['rows']], ['expired']*2)
        self.assertNotIn('sendTransaction', [method for method, _ in self.server.calls])

    def test_batch_refusals(self):
        self.create('refusals')
        self.assertEqual(self.sync().returncode, 0)
        keys = [Pubkey.from_bytes(bytes([i])*32) for i in range(1, 23)]
        first = (keys[0], '1', 'a')
        distinct = [(key, '1', '') for key in keys]
        repeated = [(keys[0], '1', i) for i in range(61)]
        def refused(rows, reason, priced=False, cap='5002'):
            proc = self.batch('invalid', rows, priced, cap)
            self.assertNotEqual(proc.returncode, 0, rows)
            self.assertEqual(proc.stdout, b'')
            self.assertIn(reason, proc.stderr.decode())
        for value in ['0.0000000001', '1.', '.1', '01', '-1', '18446744073.709551616']:
            refused([(keys[0], value, '')], 'invalid SOL')
        refused([first, (keys[0], '1.000000000', '')], 'duplicate payment with row 2')
        refused([first, first], 'duplicate payment with row 2')
        refused([(PAYER, '1', '')], 'Duplicate Solana account')
        refused([(keys[0], '0', '')], 'zero')
        refused([first, (keys[1], '18446744073.709551615', '')], 'total exceeds')
        refused([(keys[1], '18446744073.709551615', '')], 'total with fee')
        for rows, priced in [(distinct, False), (distinct[:21], True), (repeated, False), (repeated[:58], True)]:
            refused(rows, '1232 bytes', priced)
        refused(distinct[:2], 'exceeds cap', True, '5001')
        self.balance = 2000005001
        refused(distinct[:2], 'insufficient lamports', True)
        self.balance += 1
        self.simulation = {'err': 'InsufficientFundsForRent'}
        refused(distinct[:2], 'simulation failed', True)
        with sqlite3.connect(self.args[1]) as db:
            self.assertFalse(db.execute("SELECT name FROM sqlite_master WHERE name IN ('batches','sol_plans')").fetchall())

    def test_prepare(self):
        for net in ('devnet', 'mainnet'):
            self.payment(net)

    def test_exact_budget(self):
        self.create('limits')
        self.assertEqual(self.sync().returncode, 0)
        self.fee = self.balance
        self.assertNotEqual(self.prepare(1, cap=self.fee).returncode, 0)
        self.fee = 0
        self.assertNotEqual(self.prepare(0, cap=0).returncode, 0)
        self.assertNotEqual(self.prepare(self.balance + 1, cap=0).returncode, 0)
        self.assertNotEqual(self.prepare(self.balance, cap=0).returncode, 0)
        self.assertEqual(self.prepare(self.balance - 5000).returncode, 0)
        identity = check_fee_cap(self.args, 'rent', 5000)
        check_bad_caps(self.args, 'sol_plans', 64)
        with sqlite3.connect(self.args[1]) as db:
            db.execute('ALTER TABLE sol_plans DROP COLUMN fee_cap')
        self.assertEqual(check_fee_cap(self.args, 'rent', None), identity)
        result = wallet(*self.args, 'sol-prepare', 'payer', self.port, 'new', str(OWNER), '1', str(2**64 - 1), BLOCK)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(check_fee_cap(self.args, 'rent', None), identity)
        check_fee_cap(self.args, 'new', 2**64 - 1)

    def test_extended_payments(self):
        self.create('extended')
        self.assertEqual(self.sync().returncode, 0)
        priority = ('--compute-unit-limit', '200000', '--compute-unit-price', '6')
        args = ['sol', 'sign', '--network', 'devnet', '--blockhash', BLOCK]
        self.fee = 5002
        native = ('sol-prepare', 'payer', self.port, 'priority', str(OWNER), '1')
        self.assertNotEqual(wallet(*self.args, *native, '5001', BLOCK, *priority).returncode, 0)
        result = wallet(*self.args, *native, '5002', BLOCK, *priority)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(b'Priority fee: 2 lamports', result.stderr)
        check_cost(self, args, result.stdout.strip(), 5002, [])

        def account(owner):
            info = dict(mint=str(MINT), owner=str(owner), state='initialized',
                        tokenAmount=dict(amount='10', decimals=9))
            return dict(owner=str(PROGRAM), space=165, data=dict(parsed=dict(type='account', info=info)))

        mint = dict(owner=str(PROGRAM), space=82, data=dict(parsed=dict(type='mint', info=dict(isInitialized=True, decimals=9))))
        accounts = [mint, account(PAYER)]
        sent = []

        def respond(method, params):
            if method == 'getMultipleAccounts':
                return dict(context=dict(slot=51), value=accounts)
            if method == 'getSignatureStatuses':
                return dict(value=[None])
            if method == 'sendTransaction':
                sent.append(params[0])
                return str(Transaction.from_bytes(base64.b64decode(params[0])).signatures[0])
            return self.respond(method, params)

        self.server.respond = respond
        track = wallet(*self.args, 'sol-token', 'payer', self.port, 'coin', str(MINT), str(ata(PAYER)))
        self.assertEqual(track.returncode, 0, track.stderr)
        token = ('sol-token-prepare', 'payer', self.port, 'first', 'coin', str(OWNER), '1')

        def prepare():
            return wallet(*self.args, *token, '2044282', BLOCK, *priority)

        self.assertNotEqual(prepare().returncode, 0)  # A truncated reply is not a missing account.
        accounts.append(None)
        self.balance = 2044281
        self.assertNotEqual(prepare().returncode, 0)
        self.balance += 1
        first = prepare()
        self.assertEqual(first.returncode, 0, first.stderr)
        self.assertIn(b'Account rent bound: 2039280 lamports', first.stderr)
        self.assertIn(b'Total fee bound: 2044282 lamports', first.stderr)
        raw = first.stdout.strip()
        msg = Transaction.from_bytes(base64.b64decode(raw[4:])).message
        self.assertEqual(msg.instructions[2].data, b'\x01')
        check_cost(self, args, raw, 2044282, [], MINT)
        signed = invoke(args, raw)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        for accounts[2] in (None, account(OWNER)):
            submit = subprocess.run([BINARY.with_name('sigmoid-wallet'), *self.args, 'sol-submit', 'first', self.port],
                                    input=signed.stdout, capture_output=True, timeout=10)
            self.assertEqual(submit.returncode, 0, submit.stderr)
        self.assertEqual(sent, [signed.stdout.decode().strip()] * 2)
        saved = check_payment_time(self.args, 'first', 'sol-status', 'first', self.port)
        self.genesis = MAIN
        self.assertNotEqual(wallet(*self.args, 'sol-status', 'first', self.port).returncode, 0)
        self.assertEqual(json.loads(view(*self.args, 'outcome', 'first').stdout)['result'], saved)
        self.genesis = DEV
        native_signed = invoke(args, result.stdout)
        submit = subprocess.run([BINARY.with_name('sigmoid-wallet'), *self.args, 'sol-submit', 'priority', self.port],
                                input=native_signed.stdout, capture_output=True, timeout=10)
        self.assertEqual(submit.returncode, 0, submit.stderr)
        check_payment_time(self.args, 'priority', 'sol-status', 'priority', self.port)
        self.fee = 5000
        existing = wallet(*self.args, *token[:3], 'again', *token[4:], str(2**64 - 1), BLOCK)
        self.assertEqual(existing.stdout.strip(), packet(amount=1), existing.stderr)
        check_fee_cap(self.args, 'again', 2**64 - 1)
        check_fee_cap(self.args, 'first', 2044282)
        plan = json.loads(view(*self.args, 'plan', 'again').stdout)['result']
        self.assertEqual(plan['payload'].encode(), existing.stdout.strip())
        signed = invoke(args, existing.stdout)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        submit = subprocess.run([BINARY.with_name('sigmoid-wallet'), *self.args, 'submit-plan', '1', 'again',
                                 plan['identity'], 'payer', 'devnet', self.port],
                                input=signed.stdout, capture_output=True, timeout=10)
        self.assertEqual(submit.returncode, 0, submit.stderr)
        result = json.loads(submit.stdout)['result']
        self.assertEqual(result['identity'], plan['identity'])
        self.assertIs(result['submitted'], True)
        self.assertIs(result['confirmed'], False)
        self.assertEqual(sent[-1], signed.stdout.decode().strip())

    def test_mcp_solana(self):
        self.create('preview')
        self.assertEqual(self.sync().returncode, 0)
        dest, _, _ = self.reference(100)
        before = [dict(lamports=self.balance), None]
        after = [dict(lamports=self.balance - 5100), dict(lamports=100)]

        def respond(method, params):
            if method == 'getMultipleAccounts':
                return dict(context=dict(slot=51), value=before)
            if method == 'simulateTransaction':
                return dict(context=dict(slot=51), value=dict(err=None, accounts=after))
            if method == 'getFeeForMessage':
                return dict(context=dict(slot=51), value=5000)
            return self.respond(method, params)

        self.server.respond = respond
        payment = dict(kind='sol', to=dest, amount='100', fee_cap='5000')
        preview = agent(self.args[1], 'payer', self.port, **payment)
        payload = prepared(self.args[1], 'payer', self.port, payment, preview)
        result = self.prepare(100)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), payload.encode())
        report = json.loads(wallet(*self.args, 'sol-preview', 'rent', self.port).stdout)
        self.assertEqual(report['status'], 'complete')
        compare_preview(preview, self.args, 'rent', report)
        self.assertEqual(agent(self.args[1], 'payer', self.port, plan='rent'), preview)
        self.assertNotIn(result.stdout.decode().strip(), str(preview))
        self.assertNotIn('sendTransaction', [m for m, _ in self.server.calls])

    def test_mcp_spl(self):
        self.create('spl-preview')
        self.assertEqual(self.sync().returncode, 0)

        def account(owner, units, parsed):
            if parsed:
                info = dict(mint=str(MINT), owner=str(owner), state='initialized',
                            tokenAmount=dict(amount=str(units), decimals=9))
                data = dict(parsed=dict(type='account', info=info))
            else:
                raw = bytes(MINT) + bytes(owner) + units.to_bytes(8, 'little') + bytes(36) + bytes([1]) + bytes(56)
                data = [base64.b64encode(raw).decode(), 'base64']
            return dict(owner=str(PROGRAM), space=165, data=data)

        def respond(method, params):
            if method == 'getMultipleAccounts':
                if params[1]['encoding'] == 'jsonParsed':
                    mint = dict(owner=str(PROGRAM), space=82, data=dict(parsed=dict(
                        type='mint', info=dict(isInitialized=True, decimals=9))))
                    rows = [mint, account(PAYER, 1, True), account(OWNER, 0, True)][:len(params[0])]
                else:
                    rows = [dict(lamports=5002), account(PAYER, 1, False), account(OWNER, 0, False)]
                return dict(context=dict(slot=51), value=rows)
            if method == 'simulateTransaction':
                rows = [dict(lamports=0), account(PAYER, 0, False), account(OWNER, 1, False)]
                return dict(context=dict(slot=51), value=dict(err=None, accounts=rows))
            if method == 'getFeeForMessage':
                return dict(context=dict(slot=51), value=5002)
            return self.respond(method, params)

        self.server.respond = respond
        track = wallet(*self.args, 'sol-token', 'payer', self.port, 'coin', str(MINT), str(ata(PAYER)))
        self.assertEqual(track.returncode, 0, track.stderr)
        payment = dict(kind='spl', asset='coin', to=str(OWNER), amount='1', fee_cap='5002',
                       compute_unit_limit='200000', compute_unit_price='6')
        preview = agent(self.args[1], 'payer', self.port, **payment)
        payload = prepared(self.args[1], 'payer', self.port, payment, preview)
        result = wallet(*self.args, 'sol-token-prepare', 'payer', self.port, 'pay', 'coin', str(OWNER), '1',
                        '5002', BLOCK, '--compute-unit-limit', '200000', '--compute-unit-price', '6')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), payload.encode())
        report = json.loads(wallet(*self.args, 'sol-preview', 'pay', self.port).stdout)
        self.assertEqual(report['status'], 'complete', report)
        compare_preview(preview, self.args, 'pay', report)
        self.assertEqual(agent(self.args[1], 'payer', self.port, plan='pay'), preview)
        self.assertNotIn('sendTransaction', [m for m, _ in self.server.calls])

    def test_preview(self):
        self.create('preview')
        self.assertEqual(self.sync().returncode, 0)
        raw = self.prepare(100)
        self.assertEqual(raw.returncode, 0, raw.stderr)
        payer = SOL.split(':')[3]
        dest, msg, _ = self.reference(100)
        before = [dict(lamports=self.balance), None]
        after = [dict(lamports=self.balance-5100), dict(lamports=100)]
        simulation = dict(err=None, accounts=after)
        slot, reads = 52, []

        def respond(method, params):
            if method == 'getMultipleAccounts':
                reads.append(params)
                return dict(context=dict(slot=50 if len(reads) == 1 else 53),
                            value=before if len(reads) == 1 else again)
            if method == 'simulateTransaction':
                return dict(context=dict(slot=slot), value=simulation)
            if method == 'getFeeForMessage':
                return dict(context=dict(slot=51), value=self.fee)
            return self.respond(method, params)

        self.server.respond = respond
        again = before
        saved = without_previews(self.args[1])

        def preview(status):
            reads.clear()
            result = wallet(*self.args, 'sol-preview', 'rent', self.port)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(without_previews(self.args[1]), saved)
            report = json.loads(result.stdout)
            stored = stored_preview(self, self.args, 'rent', report)
            self.assertEqual(stored['synced'], {'id': '50'})
            self.assertEqual(stored['observation'], 'stale' if report['point'] else 'unknown')
            self.assertEqual(report['status'], status, report)
            if status in ('failed', 'unavailable'):
                self.assertTrue(report['reason'])
                self.assertEqual(report['changes'], [])
            return report

        report = preview('complete')
        self.assertEqual(report['point'], {'kind': 'slot', 'id': '52', 'height': '52'})
        self.assertEqual({r['account']: r['delta'] for r in report['changes']}, {payer: '-100', dest: '100'})
        self.assertEqual(reads[1][1]['minContextSlot'], 52)
        self.assertEqual(reads[0][0], [payer, dest])
        self.assertIn(('simulateTransaction', [raw.stdout.decode().strip(), dict(
            encoding='base64', commitment='finalized', minContextSlot=51, sigVerify=False,
            replaceRecentBlockhash=False, accounts=dict(encoding='base64', addresses=[payer, dest]))]),
            self.server.calls)
        self.assertIn(('getFeeForMessage', [base64.b64encode(bytes(msg)).decode(),
                      dict(commitment='finalized', minContextSlot=50)]), self.server.calls)
        for slot in (49, 54, -1, None):
            preview('unavailable')
        slot = 52
        again = [dict(lamports=self.balance-1), None]
        preview('unavailable')
        again = before
        simulation['replacementBlockhash'] = {}
        preview('unavailable')
        del simulation['replacementBlockhash']
        simulation['err'] = 'AccountNotFound'
        preview('failed')
        simulation['err'] = 'BlockhashNotFound'
        preview('unavailable')
        simulation['err'] = None
        simulation['accounts'] = after[:1]
        preview('unavailable')
        simulation['accounts'] = after
        for after[1] in (None, {}, dict(lamports='100'), dict(lamports=2**64)):
            report = preview('partial')
            self.assertEqual([r['account'] for r in report['missing']], [dest])
            self.assertEqual([r['account'] for r in report['changes']], [payer])
        after[1] = dict(lamports=100)
        for self.fee in (5001, 4999, '5000', None):
            report = preview('partial')
            self.assertEqual([r['account'] for r in report['missing']], [payer])
        self.height += 1
        preview('unavailable')
        self.genesis = MAIN
        self.assertNotEqual(wallet(*self.args, 'sol-preview', 'rent', self.port).returncode, 0)
        self.genesis = DEV
        self.assertNotEqual(wallet(*self.args, 'sol-preview', 'unknown', self.port).returncode, 0)
        with sqlite3.connect(self.args[1]) as db:
            db.execute('UPDATE sol_plans SET hash=?', ('1' * 32,))
        self.assertNotEqual(wallet(*self.args, 'sol-preview', 'rent', self.port).returncode, 0)

    def result(self, *args):
        proc = view(*self.args, *args)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        return json.loads(proc.stdout)['result']

    def test_balance_slots(self):
        self.create('slots')
        self.assertEqual(self.sync().returncode, 0)
        self.assertEqual(self.prepare(100).returncode, 0)
        token_slot = 50

        def respond(method, params):
            if method != 'getMultipleAccounts':
                return self.respond(method, params)
            info = dict(mint=str(MINT), owner=str(PAYER), state='initialized',
                        tokenAmount=dict(amount='10', decimals=9))
            return dict(context=dict(slot=token_slot), value=[
                dict(owner=str(PROGRAM), space=82, data=dict(parsed=dict(
                    type='mint', info=dict(isInitialized=True, decimals=9)))),
                dict(owner=str(PROGRAM), space=165, data=dict(parsed=dict(type='account', info=info)))])

        self.server.respond = respond

        def track():
            return wallet(*self.args, 'sol-token', 'payer', self.port, 'coin', str(MINT), str(ata(PAYER)))

        self.assertEqual(track().returncode, 0)
        msg = bytes(Transaction.from_bytes(base64.b64decode(packet(amount=1)[4:])).message)
        with sqlite3.connect(self.args[1]) as db:
            db.execute('INSERT INTO sol_plans(id,name,network,payer,hash,expiry,message) VALUES(?,?,?,?,?,?,?)',
                       ('pay', 'payer', 'devnet', str(PAYER), BLOCK, '190', 'spl:' + base64.b64encode(msg).decode()))
            db.execute('CREATE TABLE previews(plan TEXT PRIMARY KEY,identity TEXT,at INTEGER,report TEXT)')
            db.execute('ALTER TABLE sol_accounts DROP COLUMN slot')
            db.execute('ALTER TABLE spl DROP COLUMN slot')
            db.commit()
            for plan in ('rent', 'pay'):
                report = dict(version=1, plan=plan, status='partial', reason=None, changes=[],
                              missing=[dict(account=str(PAYER), asset=dict(kind='native', id=None, decimals=9),
                                            reason='Missing')], fee=dict(max='5000'), point=None)
                identity = self.result('plan', plan)['identity']
                db.execute('INSERT INTO previews VALUES(?,?,123,?)', (plan, identity, json.dumps(report)))

        def check(sim, native, token):
            point = dict(kind='slot', id=str(sim), height=str(sim))
            with sqlite3.connect(self.args[1]) as db:
                db.execute("UPDATE previews SET report=json_set(report,'$.point',json(?))", (json.dumps(point),))
            original = Path(self.args[1]).read_bytes()
            for plan, age, saved in [('rent', native, self.slot), ('pay', token, min(self.slot, token_slot))]:
                result = self.result('preview', plan)
                self.assertEqual(result['observation'], age, result)
                self.assertEqual(result['synced'], None if age == 'unknown' else dict(id=str(saved)))
            self.assertEqual(Path(self.args[1]).read_bytes(), original)

        check(50, 'unknown', 'unknown')
        self.assertEqual(track().returncode, 0)
        check(50, 'unknown', 'unknown')
        for n in (2**53, 2**64 - 2):
            self.slot = n
            self.assertEqual(self.sync().returncode, 0)
            self.assertEqual(self.result('sol-show', 'payer')['slot'], str(n))
            check(n, 'fresh', 'stale')
            token_slot = n + 1
            self.assertEqual(track().returncode, 0)
            self.assertEqual(self.result('sol-token-show', 'payer', 'coin')['slot'], str(n + 1))
            check(n + 1, 'stale', 'stale')
            check(n, 'fresh', 'fresh')
            check(n - 1, 'fresh', 'fresh')
        self.slot += 1
        self.assertEqual(self.sync().returncode, 0)
        check(2**64 - 1, 'fresh', 'fresh')
        self.balance -= 1
        for self.slot in (None, -1, '51', 1.5, 2**64):
            token_slot = self.slot
            self.assertNotEqual(self.sync().returncode, 0)
            self.assertNotEqual(track().returncode, 0)
        saved = self.result('sol-show', 'payer')
        self.assertEqual((saved['balance'], saved['slot']), (str(2**64 - 1), str(2**64 - 1)))
        self.assertEqual(self.result('sol-token-show', 'payer', 'coin')['slot'], str(2**64 - 1))

    def test_token_preview(self):
        self.create('token-preview')
        self.assertEqual(self.sync().returncode, 0)
        msg = bytes(Transaction.from_bytes(base64.b64decode(packet(amount=1)[4:])).message)
        with sqlite3.connect(self.args[1]) as db:
            db.execute('CREATE TABLE sol_plans(id,name,network,payer,hash,expiry,message)')
            db.execute('INSERT INTO sol_plans VALUES(?,?,?,?,?,?,?)', ('pay', 'payer', 'devnet',
                       str(PAYER), BLOCK, '190', 'spl:' + base64.b64encode(msg).decode()))

        def account(owner, units, mint=MINT, state=1):
            data = bytes(mint) + bytes(owner) + units.to_bytes(8, 'little') + bytes(36) + bytes([state]) + bytes(56)
            return dict(owner=str(PROGRAM), space=165, data=[base64.b64encode(data).decode(), 'base64'])

        before = [dict(lamports=5001), account(PAYER, 1), account(OWNER, 0)]
        after = [dict(lamports=1), account(PAYER, 0), account(OWNER, 1)]

        def respond(method, params):
            if method == 'getMultipleAccounts':
                return dict(context=dict(slot=51), value=before)
            if method == 'simulateTransaction':
                return dict(context=dict(slot=51), value=dict(err=None, accounts=after))
            if method == 'getFeeForMessage':
                return dict(context=dict(slot=51), value=5000)
            return self.respond(method, params)

        self.server.respond = respond
        for after[2] in (account(PAYER, 1), account(OWNER, 1, PAYER), account(OWNER, 1, state=2),
                         dict(account(OWNER, 1), owner=str(PAYER)), None, {}):
            result = wallet(*self.args, 'sol-preview', 'pay', self.port)
            self.assertEqual(result.returncode, 0, result.stderr)
            report = json.loads(result.stdout)
            self.assertEqual(report['status'], 'partial', report)
            self.assertEqual([r['account'] for r in report['missing']], [str(OWNER)])
            self.assertEqual([r['account'] for r in report['changes']], [str(PAYER)] * 2)
        before[2], after[2] = None, account(OWNER, 1)
        result = wallet(*self.args, 'sol-preview', 'pay', self.port)
        report = json.loads(result.stdout)
        self.assertEqual(report['status'], 'partial')
        self.assertEqual([r['account'] for r in report['missing']], [str(OWNER)])

    def test_payment_errors(self):
        self.create('invalid')
        self.assertEqual(self.sync().returncode, 0)
        self.assertNotEqual(self.prepare(100, block='1'*32).returncode, 0)
        self.assertNotEqual(self.prepare(100, cap=4999).returncode, 0)
        self.assertNotEqual(self.prepare(self.balance-4999).returncode, 0)
        self.height += 1
        self.assertNotEqual(self.prepare(100).returncode, 0)
        self.height -= 1
        self.valid = False
        self.assertNotEqual(self.prepare(100).returncode, 0)
        self.valid = True
        for self.simulation in ({'err': 'BlockhashNotFound'}, {'err': None, 'replacementBlockhash': {}}, {}):
            self.assertNotEqual(self.prepare(100).returncode, 0)
        self.simulation = {'err': None}
        self.assertEqual(self.prepare(self.balance-5000).returncode, 0)

    def test_coverage(self):
        self.create('partial')
        self.assertIn(b'history: incomplete', self.sync('2').stdout)
        self.first = 10
        partial = self.sync()
        self.assertIn(b'history: incomplete', partial.stdout)
        self.genesis = MAIN
        self.assertNotEqual(self.sync().returncode, 0)
        self.genesis = DEV
        self.balance += 1
        self.assertNotEqual(self.sync().returncode, 0)
        self.balance = 0
        self.block = SIGS[0]
        self.assertNotEqual(self.sync().returncode, 0)
        self.block = BLOCK
        self.signatures[1]['signature'] = BLOCK
        self.assertNotEqual(self.sync().returncode, 0)
        self.assertEqual(wallet(*self.args, 'sol-show', 'payer').stdout, partial.stdout)
