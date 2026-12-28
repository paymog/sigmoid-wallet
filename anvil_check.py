from contextlib import contextmanager
from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler, HTTPServer
from threading import Thread
from eth_utils import keccak
import json
import sqlite3
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
import uniswap as uni
import vault

from eth_abi import decode, encode
from eth_account import Account
import rlp

from check import BINARY, PHRASE, check_substitution, invoke
from test_profiles import ETH, PATH
from test_results import check_payment_time, stored_preview, view
from test_wallet import wallet
from test_mcp import agent, compare_preview, offline, prepared

TO = '0x' + '12' * 20
CAP = 30_000_000_000
TIP = 2_000_000_000
VALUE = 2**80 + 17
TRANSFER = '6024353354033355602435600435540160043555600160005260206000f3'


def token_code(scale=6, transfer=TRANSFER):
    # Storage is keyed by address. Only the test sender has initial funds.
    code = '0x60003560e01c8063313ce56714601c576370a0823114602757603456'
    return code + f'5b60{scale:02x}60005260206000f35b6004355460005260206000f35b' + transfer


@contextmanager
def proxy(reply):
    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_POST(self):
            data = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
            fields = reply(data['method'], *data['params'])
            if fields is None:
                return
            body = json.dumps(dict(jsonrpc='2.0', id=data['id'], **fields)).encode()
            self.send_response(200)
            self.send_header('Content-Length', str(len(body)))
            self.end_headers()
            self.wfile.write(body)

    with HTTPServer(('127.0.0.1', 0), Handler) as server:
        Thread(target=server.serve_forever, args=(0.02,), daemon=True).start()
        try:
            yield str(server.server_port)
        finally:
            server.shutdown()


class Node(unittest.TestCase):
    def launch(self, command, listening):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.args = ('--db', str(Path(tmp.name) / 'wallet.db'))
        node = subprocess.Popen(command, cwd=tmp.name, stdout=subprocess.PIPE, text=True)
        self.addCleanup(node.stdout.close)
        self.addCleanup(node.wait, 5)
        self.addCleanup(node.terminate)
        for line in node.stdout:
            if listening in line:
                self.port = line.strip().rsplit(':', 1)[1]
                return
        self.fail(f'{command[0]} did not start')

    def profile(self, chain, net):
        self.root = self.rpc('eth_getBlockByNumber', '0x0', False)['hash']
        self.ok('create', 'alice', chain, '--network', net, ETH, '--path', PATH)
        self.sync()

    def rpc(self, method, *args):
        conn = HTTPConnection('127.0.0.1', int(getattr(self, 'local', self.port)), timeout=5)
        try:
            conn.request('POST', '/', json.dumps(dict(jsonrpc='2.0', id=1, method=method, params=args)),
                         {'Content-Type': 'application/json'})
            reply = json.load(conn.getresponse())
            self.assertIn('result', reply)
            return reply['result']
        finally:
            conn.close()

    def ok(self, *args):
        result = wallet(*self.args, *args)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout

    def sync(self):
        return self.ok('evm-sync', 'alice', self.port, self.root, '5')

    def prepare(self, value=VALUE, budget=CAP * 21000, plan='rent'):
        return ('evm-prepare', 'alice', self.port, plan, TO, hex(value), hex(TIP), hex(CAP), hex(budget))

    def refused(self, *args):
        result = wallet(*self.args, *args)
        self.assertNotEqual(result.returncode, 0, result)
        self.assertFalse(result.stdout)
        return result.stderr

    def report(self, plan, port):
        report = json.loads(self.ok('evm-preview', plan, port))
        stored_preview(self, self.args, plan, report)
        return report

    def preview(self, plan='rent', gas=21000, cap=CAP):
        head = self.rpc('eth_getBlockByNumber', 'latest', False)
        report = self.report(plan, self.port)
        self.assertEqual(report['status'], 'complete', report)
        self.assertEqual(report['version'], 1)
        self.assertEqual(report['plan'], plan)
        self.assertEqual(report['point'], dict(kind='block', id=head['hash'], height=str(int(head['number'], 16))))
        self.assertEqual(report['fee'], {'max': str(gas * cap)})
        self.assertIsNone(report['reason'])
        self.assertEqual(report['missing'], [])
        return report['changes']

    def balances(self, recipient=None, token=False):
        def balance(owner):
            data = '0x70a08231' + owner[2:].zfill(64)
            return int(self.rpc('eth_call', {'to': TO, 'data': data}, 'latest'), 16)

        amounts = [int(self.rpc('eth_getBalance', ETH, 'latest'), 16)]
        if token:
            amounts.extend([balance(ETH), balance(recipient)])
        elif recipient:
            amounts.append(int(self.rpc('eth_getBalance', recipient, 'latest'), 16))
        return amounts

    def compare(self, preview, receipt, before, recipient=None, token=False):
        after = self.balances(recipient, token)
        after[0] += int(receipt['gasUsed'], 16) * int(receipt['effectiveGasPrice'], 16)
        self.assertEqual(len(preview), len(before))
        for i, (change, a, b) in enumerate(zip(preview, before, after)):
            dest = recipient and i == len(before) - 1
            asset = (dict(kind='token', id=TO, decimals=6) if token and i
                     else dict(kind='native', id=None, decimals=18))
            self.assertEqual(change, dict(account=recipient if dest else ETH.lower(),
                                         role='recipient' if dest else 'sender', asset=asset,
                                         before=str(a), after=str(b), delta=str(b - a)))

    def submit(self, data, port=None, plan='rent'):
        return subprocess.run([BINARY.with_name('sigmoid-wallet'), *self.args, 'evm-submit', plan, port or self.port],
                              input=data, capture_output=True, timeout=20)

    def status(self):
        return self.ok('evm-status', 'rent', self.port).decode().strip()

    def check_payment(self, signed, gas, recipient, token=False):
        preview = self.preview(gas=gas)
        before = self.balances(recipient, token)
        sent = self.submit(signed)
        self.assertEqual(sent.returncode, 0, sent.stderr)
        txid = '0x' + keccak(bytes.fromhex(signed.decode().strip()[2:])).hex()
        self.assertEqual(sent.stdout.decode().split()[0], txid)
        receipt = self.mine(txid)
        self.assertEqual(receipt['status'], '0x1')
        self.assertIn(txid + ' confirmed at ', self.status())
        self.assertLessEqual(int(receipt['gasUsed'], 16) * int(receipt['effectiveGasPrice'], 16), gas * CAP)
        self.compare(preview, receipt, before, recipient, token)
        expected = ['0', str(-VALUE), str(VALUE)] if token else [str(-VALUE), str(VALUE)]
        self.assertEqual([row['delta'] for row in preview], expected)


class Reth(Node):
    def start(self, transfer=None):
        genesis = json.loads(subprocess.check_output(['reth', 'dump-genesis', '--chain', 'dev']))
        genesis['config']['chainId'] = 11155111
        genesis['alloc'] = {ETH: dict(balance=hex(VALUE + CAP * 100000))}
        if transfer:
            storage = {'0x' + ETH[2:].zfill(64): f'0x{VALUE:064x}'}
            genesis['alloc'][TO] = dict(balance='0x0', code=token_code(6, transfer), storage=storage)
        self.launch(['reth', 'node', '--dev', '--chain', json.dumps(genesis), '--datadir', '.',
                     '--addr', '127.0.0.1', '--netrestrict', '127.0.0.0/8', '--disable-nat',
                     '--ipcdisable', '--with-unused-ports', '--color', 'never', '--log.file.max-files', '0'],
                    'RPC HTTP server started url=127.0.0.1:')
        self.profile('eth', 'sepolia')

    def mine(self, txid):
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            receipt = self.rpc('eth_getTransactionReceipt', txid)
            if receipt:
                return receipt
            time.sleep(0.05)
        self.fail(f'Reth did not mine {txid}')

    def test_native(self):
        self.start()
        unsigned = self.ok(*self.prepare())

        def unsupported(method, *params):
            if method == 'eth_simulateV1':
                return {'error': {'code': -32601, 'message': 'Method not found'}}
            return {'result': self.rpc(method, *params)}

        with proxy(unsupported) as port:
            report = self.report('rent', port)
            self.assertEqual(report['status'], 'unavailable')
            self.assertIn('eth_simulateV1', report['reason'])
            self.assertEqual(report['changes'], [])
        signed = invoke(['eth', 'sign', '--network', 'sepolia'], unsigned)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        self.check_payment(signed.stdout, 21000, TO)

    def token(self, transfer):
        self.start(transfer)
        self.ok('evm-token', 'alice', self.port, 'coin', TO, '6')
        return self.ok('evm-token-prepare', 'alice', self.port, 'rent', 'coin', '0x' + '34' * 20,
                       hex(VALUE), hex(TIP), hex(CAP), hex(CAP * 100000))

    def test_token(self):
        signed = invoke(['eth', 'sign', '--network', 'sepolia'], self.token(TRANSFER))
        self.assertEqual(signed.returncode, 0, signed.stderr)
        self.check_payment(signed.stdout, 100000, '0x' + '34' * 20, True)

    def revert(self, data):
        # Preparation uses nonzero gas prices. Revert only in the zero-price preview.
        size = len(data) // 2
        success = '600160005260206000f3'
        self.token(f'3a15604457{success}5b60{size:02x}605160003960{size:02x}6000fd{data}')
        calls = []

        def capture(method, *params):
            result = self.rpc(method, *params)
            if method == 'eth_simulateV1':
                calls.append(result[0]['calls'][3])
            return {'result': result}

        with proxy(capture) as port:
            report = self.report('rent', port)
        self.assertEqual(calls[0]['status'], '0x0')
        self.assertEqual(calls[0]['error']['code'], 3)
        self.assertEqual(calls[0]['error'].get('data', '0x'), '0x' + data)
        self.assertEqual(report['status'], 'failed', report)
        self.assertEqual(report['changes'], [])

    def test_empty_revert(self):
        self.revert('')

    def test_revert_reason(self):
        self.revert('08c379a0' + f'{32:064x}{6:064x}' + b'denied'.hex().ljust(64, '0'))


class Anvil(Node):
    def start(self, chain, net, identity):
        self.launch(['anvil', '--host', '127.0.0.1', '--port', '0', '--accounts', '0',
                     '--chain-id', str(identity), '--no-mining'], 'Listening on 127.0.0.1:')
        self.rpc('anvil_setBalance', ETH, hex(VALUE + CAP * 21000))
        self.profile(chain, net)

    def mine(self, txid):
        self.assertEqual(self.status(), txid + ' pending')
        self.rpc('evm_mine')
        return self.rpc('eth_getTransactionReceipt', txid)

    def swap_args(self, name='offer', a=uni.A, b=uni.B, fee=uni.FEE, amount=10**12, bps=50, seconds=900, port=None):
        return ('evm-swap-quote', 'alice', port or self.port, name, a, b, str(fee), str(amount), str(bps), str(seconds))

    def quotes(self):
        with sqlite3.connect(self.args[1]) as db:
            if not db.execute("SELECT 1 FROM sqlite_master WHERE name='swap_quotes'").fetchone():
                return {}
            db.row_factory = sqlite3.Row
            return {row['id']: dict(row) for row in db.execute('SELECT * FROM swap_quotes')}

    def sign_call(self, prefix, to, data, *flags):
        nonce = int(self.rpc('eth_getTransactionCount', ETH, 'latest'), 16)
        fields = [1, nonce, TIP, CAP, 400000, bytes.fromhex(to[2:]), 0, bytes.fromhex(data[2:]), []]
        request = f'{prefix}:0x02'.encode() + rlp.encode(fields).hex().encode()
        result = invoke(['eth', 'sign', '--network', 'mainnet', *flags], request)
        self.assertEqual(result.returncode, 0, result.stderr)
        signed = result.stdout.decode().strip()
        self.assertEqual(Account.recover_transaction(signed), ETH)
        self.assertEqual(rlp.decode(bytes.fromhex(signed[4:]))[7], fields[7])
        return signed

    def execute_call(self, signed):
        txid = self.rpc('eth_sendRawTransaction', signed)
        self.rpc('evm_mine')
        return self.rpc('eth_getTransactionReceipt', txid)['status']

    def test_signed_swaps(self):
        self.start('eth', 'mainnet', 1)
        pool = uni.Pool(self.rpc, ETH)
        self.rpc('anvil_stopImpersonatingAccount', ETH)

        for a, b, amount in [(uni.A, uni.B, 1234567), (uni.B, uni.A, 10**18)]:
            approval = uni.call('approve(address,uint256)', ['address', 'uint256'], uni.ROUTER, amount)
            self.assertEqual(self.execute_call(self.sign_call('approve', a, approval)), '0x1')
            before = pool.balance(a), pool.balance(b)
            expected = int(pool.read(uni.QUOTER, pool.quote(a, b, amount))[:66], 16)
            deadline = int(self.rpc('eth_getBlockByNumber', 'latest', False)['timestamp'], 16) + 900
            signed = self.sign_call('swap', uni.ROUTER, pool.swap(a, b, amount, expected, deadline))
            snapshot = self.rpc('evm_snapshot')
            self.rpc('evm_setNextBlockTimestamp', deadline + 1)
            self.assertEqual(self.execute_call(signed), '0x0')
            self.assertEqual((pool.balance(a), pool.balance(b)), before)
            self.assertTrue(self.rpc('evm_revert', snapshot))
            self.assertEqual(self.execute_call(signed), '0x1')
            self.assertEqual(pool.balance(a), before[0] - amount)
            self.assertEqual(pool.balance(b), before[1] + expected)

    def prepare_swap(self, plan='rent', quote='offer', port=None):
        return ('evm-swap-prepare', 'alice', port or self.port, plan, quote, hex(TIP), hex(CAP), hex(CAP * 500000))

    def sign_mainnet(self, payload):
        signed = invoke(['eth', 'sign', '--network', 'mainnet'], payload)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        self.assertEqual(Account.recover_transaction(signed.stdout.strip().decode()), ETH)
        return signed.stdout

    def swap_pool(self):
        self.start('eth', 'mainnet', 1)
        pool = uni.Pool(self.rpc, ETH)
        self.rpc('anvil_stopImpersonatingAccount', ETH)
        self.sync()
        return pool

    def swap_approval(self, token, amount, plan='grant'):
        asset = 'first' if token == uni.A else 'second'
        self.ok('evm-token', 'alice', self.port, asset, token, '6' if token == uni.A else '18')
        args = list(self.approve(plan, amount, token, uni.ROUTER))
        args[4] = asset
        payload = json.loads(self.ok(*args))['result']['payload']
        sent = self.submit(self.sign_mainnet(payload.encode()), plan=plan)
        self.assertEqual(sent.returncode, 0, sent.stderr)
        self.rpc('evm_mine')
        self.assertIn(b'allowance set', self.ok('evm-status', plan, self.port))
        self.sync()

    def test_swap_settlement(self):
        pool = self.swap_pool()
        for a, b, amount, name in [(uni.A, uni.B, 1234567, 'first'), (uni.B, uni.A, 10**18, 'second')]:
            self.ok(*self.swap_args(name, a, b, amount=amount, bps=0))
            row = self.quotes()[name]
            expected = int(row['minimum'])
            self.swap_approval(a, amount, 'grant-' + name)
            before = pool.balance(a), pool.balance(b)
            plan = 'trade-' + name
            calls = []
            head = self.rpc('eth_getBlockByNumber', 'latest', False)['hash']

            def observe(method, *params):
                if method in ('eth_getBalance', 'eth_call', 'eth_estimateGas'):
                    calls.append((method, *params))
                return self.rpc(method, *params)

            with proxy(lambda method, *params: dict(result=observe(method, *params))) as port:
                payload = self.ok(*self.prepare_swap(plan, name, port))
            self.assertTrue(payload.startswith(b'swap:0x02'))
            self.assertEqual(payload.strip(), self.plan(plan)['payload'].encode())
            self.assertIn(b'already used', self.refused(*self.prepare_swap('again', name)))
            fields = rlp.decode(bytes.fromhex(payload[9:].decode()))
            data = pool.swap(a, b, amount, expected, int(row['deadline']))
            self.assertEqual('0x' + fields[7].hex(), data)
            simulation = {'from': ETH.lower(), 'to': uni.ROUTER, 'data': data,
                          'gas': hex(int.from_bytes(fields[4])), 'maxPriorityFeePerGas': hex(TIP),
                          'maxFeePerGas': hex(CAP)}
            tag = dict(blockHash=head, requireCanonical=True)
            self.assertIn(('eth_call', simulation, tag), calls)
            self.assertTrue(all(state == tag for _, _, state in calls))
            self.assertFalse(any(isinstance(tx, dict) and tx['to'] == uni.QUOTER for _, tx, _ in calls))
            calls.clear()
            review = json.loads(view(*self.args, 'review', plan).stdout)['result']
            self.assertIn(f'Minimum output (base units): {expected}', review['swap'])
            preview = self.report(plan, self.port)
            self.assertEqual([int(c['delta']) for c in preview['changes'][1:]], [-amount, expected], preview)
            signed = self.sign_mainnet(payload)
            _, nonce, tip, cap, gas, router, _, call, _ = fields
            other = Account.from_key((2).to_bytes(32)).sign_transaction(dict(type=2, chainId=1, nonce=int.from_bytes(nonce),
                maxPriorityFeePerGas=int.from_bytes(tip), maxFeePerGas=int.from_bytes(cap),
                gas=int.from_bytes(gas), to=router, value=0, data=call, accessList=[]))
            self.assertIn(b'Wrong signer', self.submit(b'0x' + other.raw_transaction.hex().encode(), plan=plan).stderr)
            for word in (3, 6):
                altered = bytearray.fromhex(signed.decode().strip()[2:])
                altered[altered.index(fields[7]) + 4 + word * 32 + 31] ^= 1
                self.assertNotEqual(self.submit(('0x' + altered.hex()).encode(), plan=plan).returncode, 0)

            posts = []

            def ambiguous(method, *params):
                if method == 'eth_sendRawTransaction':
                    with sqlite3.connect(self.args[1]) as db:
                        posts.append(db.execute('SELECT signed FROM evm_attempts WHERE plan=?', (plan,)).fetchone())
                    self.rpc(method, *params)
                    return None
                return dict(result=observe(method, *params))

            with proxy(ambiguous) as port:
                sent = self.submit(signed, port, plan)
            self.assertIn(('eth_call', simulation, tag), calls)
            self.assertTrue(all(state == tag for _, _, state in calls))
            self.assertIn(b'submission unknown', sent.stdout, sent.stderr)
            self.assertEqual(posts, [(signed.strip().decode(),)])
            self.assertEqual(self.plan(plan)['state'], 'attempting')
            self.assertIn(b'pending', self.submit(signed, plan=plan).stdout)
            self.rpc('evm_mine')
            status = self.ok('evm-status', plan, self.port).decode()
            for value in ['confirmed at', 'swap complete', f'input spent {amount}', f'output received {expected}', 'Not final']:
                self.assertIn(value, status)
            self.assertEqual(status.count('block balances agree'), 2)
            self.assertEqual((pool.balance(a), pool.balance(b)), (before[0] - amount, before[1] + expected))
            self.assertIn('swap complete', json.dumps(self.approval_result(plan)))
            self.sync()

    def test_swap_gate(self):
        self.swap_pool()
        amount = 10**12
        self.ok(*self.swap_args())
        self.assertIn(b'evm-approve', self.refused(*self.prepare_swap()))
        self.swap_approval(uni.A, amount - 1)
        self.assertIn(b'evm-approve', self.refused(*self.prepare_swap()))
        self.swap_approval(uni.A, 0, 'revoke')
        self.swap_approval(uni.A, amount, 'exact')
        minimum = int(self.quotes()['offer']['minimum'])
        with sqlite3.connect(self.args[1]) as db:
            db.execute("UPDATE swap_quotes SET block_time=unixepoch()-301")
        self.assertIn(b'Stale', self.refused(*self.prepare_swap()))
        self.ok(*self.swap_args('fresh'))
        args = self.prepare_swap(quote='fresh')
        self.assertIn(b'budget', self.refused(*args[:-1], '0x1'))
        self.assertIn(b'priority fee', self.refused(*args[:-3], hex(CAP + 1), *args[-2:]))
        with proxy(lambda method, *args: dict(result='0xff' if method == 'eth_getTransactionCount'
                                                else self.rpc(method, *args))) as port:
            self.assertIn(b'Stale nonce', self.refused(*self.prepare_swap(quote='fresh', port=port)))

        def ahead(method, *args):
            value = self.rpc(method, *args)
            if method == 'eth_getBlockByHash':
                value['timestamp'] = hex(int(value['timestamp'], 16) + seconds)
            return dict(result=value)

        for seconds, reason in [(301, b'Stale quote'), (901, b'deadline passed')]:
            with proxy(ahead) as port:
                self.assertIn(reason, self.refused(*self.prepare_swap(quote='fresh', port=port)))
        posts = []

        def interfere(method, *args):
            if method == 'eth_sendRawTransaction':
                posts.append(args)
            if method == 'eth_call':
                data = args[0]['data']
                if data.startswith(selector):
                    return dict(result=f'0x{value:064x}')
            if method == 'eth_getBalance' and selector == 'eth':
                return dict(result='0x0')
            return dict(result=self.rpc(method, *args))

        failures = [('0x70a08231', amount - 1, b'input token balance'),
                    ('0xdd62ed3e', amount - 1, b'evm-approve'), ('0x414bf389', minimum - 1, b'below the minimum'),
                    ('eth', 0, b'Insufficient ETH')]
        for selector, value, message in failures:
            with proxy(interfere) as port:
                self.assertIn(message, self.refused(*self.prepare_swap(quote='fresh', port=port)))
        signed = self.sign_mainnet(self.ok(*self.prepare_swap(quote='fresh')))
        for selector, value, message in failures:
            with proxy(interfere) as port:
                result = self.submit(signed, port)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stderr)
        self.assertFalse(posts)
        self.rpc('evm_setNextBlockTimestamp', int(self.quotes()['fresh']['deadline']) + 1)
        self.rpc('evm_mine')
        self.assertIn(b'deadline passed', self.submit(signed).stderr)

    def test_swap_evidence(self):
        self.swap_pool()
        self.swap_approval(uni.A, 10**12)
        self.ok(*self.swap_args())
        signed = self.sign_mainnet(self.ok(*self.prepare_swap()))
        self.assertIn(b'submitted', self.submit(signed).stdout)
        self.rpc('evm_mine')
        minimum = int(self.quotes()['offer']['minimum'])

        def altered(method, *args):
            if method == 'eth_call' and hide:
                return dict(error={'code': -32000, 'message': 'state pruned'})
            value = self.rpc(method, *args)
            if method == 'eth_getTransactionReceipt':
                logs = value['logs']
                debit, credit = (next(log for log in logs if log['address'] == t) for t in (uni.A, uni.B))
                change(logs, debit, credit)
            return dict(result=value)

        hide = False
        for change, reason in [
                (lambda logs, d, c: logs.clear(), 'missing'),
                (lambda logs, d, c: logs.append(dict(c, data='0x' + 'ff' * 32)), 'duplicate'),
                (lambda logs, d, c: c.update(address=TO), 'missing'),
                (lambda logs, d, c: c['topics'].__setitem__(2, '0x' + '00' * 12 + TO[2:]), 'missing'),
                (lambda logs, d, c: d['topics'].__setitem__(2, d['topics'][1]), 'missing'),
                (lambda logs, d, c: d.update(data=f'0x{10**12 + 1:064x}'), 'not the exact input'),
                (lambda logs, d, c: c.update(data=f'0x{minimum-1:064x}'), 'below the minimum'),
                (lambda logs, d, c: c.update(data='0x' + 'ff' * 32), 'balances disagree')]:
            with proxy(altered) as port:
                status = self.ok('evm-status', 'rent', port).decode()
            self.assertIn('swap unknown', status)
            self.assertIn(reason, status)
            self.assertNotIn('swap complete', json.dumps(self.approval_result('rent')))
        hide = True
        for amount, expected in [(minimum, 'swap complete'), (minimum - 1, 'swap differs')]:
            def change(logs, d, c):
                c.update(data=f'0x{amount:064x}')
            with proxy(altered) as port:
                status = self.ok('evm-status', 'rent', port).decode()
            self.assertIn(expected, status)
            self.assertIn('balances unavailable', status)

    def test_swap_replaced(self):
        self.swap_pool()
        self.swap_approval(uni.A, 10**12)
        self.ok(*self.swap_args())
        original = self.ok(*self.prepare_swap())
        self.assertIn(b'submitted', self.submit(self.sign_mainnet(original)).stdout)
        faster = self.ok('evm-speed-up', 'rent', self.port, 'fast', hex(2 * TIP), hex(2 * CAP), hex(CAP * 1000000))
        self.assertEqual(rlp.decode(bytes.fromhex(faster[9:].decode()))[4:], rlp.decode(bytes.fromhex(original[9:].decode()))[4:])
        sent = self.submit(self.sign_mainnet(faster), plan='fast')
        self.assertIn(b'submitted', sent.stdout, sent.stderr)
        self.rpc('evm_mine')
        status = self.status()
        self.assertIn('swap replaced by plan fast', status)
        self.assertIn('swap complete', status)

    def test_swap_cancellation(self):
        self.swap_pool()
        self.swap_approval(uni.A, 10**12)
        self.ok(*self.swap_args())
        original = self.ok(*self.prepare_swap())
        self.assertIn(b'submitted', self.submit(self.sign_mainnet(original)).stdout)
        cancel = self.ok('evm-cancel', 'rent', self.port, 'stop', hex(TIP * 2), hex(CAP * 2), hex(CAP * 42000))
        sent = self.submit(self.sign_mainnet(cancel), plan='stop')
        self.assertIn(b'submitted', sent.stdout, sent.stderr)
        self.rpc('evm_mine')
        status = self.status()
        self.assertIn('swap replaced by plan stop', status)
        self.assertNotIn('swap complete', status)
        self.assertEqual(self.approval_result('rent')['outcome'], 'replaced')

    def test_swap_reverts(self):
        pool = self.swap_pool()
        self.swap_approval(uni.A, 10**12)
        self.ok(*self.swap_args(bps=0))
        signed = self.sign_mainnet(self.ok(*self.prepare_swap()))
        expiry = int(self.quotes()['offer']['deadline'])
        snapshot = self.rpc('evm_snapshot')
        for expire in [True, False]:
            sent = self.submit(signed)
            self.assertIn(b'submitted', sent.stdout, sent.stderr)
            if expire:
                self.rpc('evm_setNextBlockTimestamp', expiry + 1)
            else:
                # A higher-tip trader moves the price in front of the submitted swap.
                trader = TO
                self.rpc('anvil_impersonateAccount', trader)
                self.rpc('anvil_setBalance', trader, hex(VALUE))
                amount = 10**20
                self.rpc('anvil_setStorageAt', uni.A, hex(int(trader, 16)), f'0x{amount:064x}')
                allowance = keccak(encode(['address', 'address'], [trader, uni.ROUTER]))
                self.rpc('anvil_setStorageAt', uni.A, hex(int.from_bytes(allowance, 'big')), f'0x{amount:064x}')
                move = self.rpc('eth_sendTransaction', {'from': trader, 'to': uni.ROUTER, 'gas': hex(500000),
                                'gasPrice': hex(2 * CAP), 'data': pool.swap(uni.A, uni.B, amount, 1, expiry)})
            self.rpc('evm_mine')
            if not expire:
                self.assertEqual(self.rpc('eth_getTransactionReceipt', move)['status'], '0x1')
            txid = sent.stdout.split()[0].decode()
            receipt = self.rpc('eth_getTransactionReceipt', txid)
            self.assertEqual(receipt['status'], '0x0', (expire, receipt['transactionIndex']))
            trace = self.rpc('debug_traceTransaction', txid, {'tracer': 'callTracer'})
            self.assertEqual(trace['revertReason'], 'Transaction too old' if expire else 'Too little received')
            fee = int(receipt['gasUsed'], 16) * int(receipt['effectiveGasPrice'], 16)
            status = self.status()
            self.assertIn('swap reverted', status)
            self.assertIn(f'gas paid {fee} wei', status)
            self.assertNotIn('output received', status)
            if expire:
                self.assertTrue(self.rpc('evm_revert', snapshot))

    def vault_args(self, amount=None, port=None, address=uni.B, asset=uni.A):
        args = ('evm-vault', 'alice', port or self.port, address, asset)
        return args if amount is None else (*args, str(amount))

    def vault_read(self, amount, supply, assets, balance, rate=(1, 1), fee=0, cap=10**24):
        block = self.rpc('eth_getBlockByNumber', 'latest', False)
        tag = dict(blockHash=block['hash'], requireCanonical=True)
        seen = []

        def record(method, *args):
            if method in ('eth_call', 'eth_getCode'):
                seen.append((method, *args))
            return dict(result=self.rpc(method, *args))

        with sqlite3.connect(self.args[1]) as db:
            before = list(db.iterdump())
            with proxy(record) as port:
                lines = self.ok(*self.vault_args(amount, port)).decode().splitlines()
            self.assertEqual(list(db.iterdump()), before)
        self.assertIn(block['hash'], '\n'.join(lines))
        expected = [('eth_getCode', address, tag) for address in (uni.A, uni.B)]

        def check(label, signature, value, address=uni.B, args=(), kind='uint256'):
            types = signature.split('(')[1][:-1].split(',') if args else []
            tx = dict(to=address, data=uni.call(signature, types, *args))
            expected.append(('eth_call', tx, tag))
            raw = self.rpc('eth_call', tx, block['number'])
            self.assertEqual(decode([kind], bytes.fromhex(raw[2:]))[0], value)
            self.assertIn(f'{label}: {value}', lines)

        check('Asset', 'asset()', uni.A, kind='address')
        check('Share decimals', 'decimals()', 8)
        check('Asset decimals', 'decimals()', 6, uni.A)
        check('Total shares', 'totalSupply()', supply)
        check('Total assets', 'totalAssets()', assets)
        check('Your shares', 'balanceOf(address)', supply, args=(ETH,))
        check('Your assets', 'balanceOf(address)', balance, uni.A, (ETH,))
        check('Deposit limit in assets', 'maxDeposit(address)', cap, args=(ETH,))
        check('Redemption limit in shares', 'maxRedeem(address)', supply, args=(ETH,))
        a, s = rate
        gross = supply * a // s
        net = gross * (10000 - fee) // 10000
        check('Fee-free assets', 'convertToAssets(uint256)', gross, args=(supply,))
        check('Assets you would receive now', 'previewRedeem(uint256)', net, args=(supply,))
        self.assertIn(f'Estimated fee in assets: {gross-net}', lines)
        if amount is not None:
            gross = amount * s // a
            net = gross * (10000 - fee) // 10000
            check('Fee-free shares', 'convertToShares(uint256)', gross, args=(amount,))
            check('Shares you would receive now', 'previewDeposit(uint256)', net, args=(amount,))
            self.assertIn(f'Estimated fee in shares: {gross-net}', lines)
        self.assertCountEqual(seen, expected)
        for text in ('not a guarantee', 'round down', 'rate, fees or code', uni.B, ETH.lower()):
            self.assertIn(text, '\n'.join(lines))

    def test_vault(self):
        self.start('eth', 'mainnet', 1)
        vault.install(self.rpc, ETH)
        initial = 10**26
        self.vault_read(None, 0, 0, initial)
        self.vault_read(0, 0, 0, initial)
        approval = uni.call('approve(address,uint256)', ['address', 'uint256'], uni.B, 101)
        self.assertEqual(self.execute_call(self.sign_call('approve', uni.A, approval)), '0x1')
        pins = ['--vault', uni.B, '--asset', uni.A]
        deposit = vault.deposit(ETH, 101)
        self.assertEqual(deposit[:10], '0x6e553f65')
        self.assertEqual(self.execute_call(self.sign_call('vault', uni.B, deposit, *pins)), '0x1')
        for a, s in [(3, 2), (2, 3)]:
            vault.configure(self.rpc, a, s, cap=500)
            for amount in [a - 1, a, a + 1]:
                self.vault_read(amount, 101, 101, initial - 101, (a, s), cap=500)
        for s in (100, 101, 102):
            vault.configure(self.rpc, 1, s)
            self.vault_read(None, 101, 101, initial - 101, (1, s))
        vault.configure(self.rpc, 2, 3, fee=500, cap=500)
        self.vault_read(500, 101, 101, initial - 101, (2, 3), 500, 500)
        redeem = vault.redeem(ETH, 101)
        self.assertEqual(redeem[:10], '0xba087652')
        vault.configure(self.rpc, paused=True)
        self.assertEqual(self.execute_call(self.sign_call('vault', uni.B, redeem, *pins)), '0x0')
        vault.configure(self.rpc)
        signed = self.sign_call('vault', uni.B, redeem, *pins)
        vault.configure(self.rpc, 1, 2)
        self.assertEqual(self.execute_call(signed), '0x1')
        self.vault_read(None, 0, 51, initial - 51, (1, 2))

    def test_vault_refusals(self):
        self.start('eth', 'sepolia', 11155111)
        vault.install(self.rpc, ETH)
        self.rpc('anvil_setCode', TO, uni.token(6))
        vault.configure(self.rpc, cap=5)
        self.assertIn(b'Wrong vault asset', self.refused(*self.vault_args(asset=TO)))
        for change in [dict(asset=ETH), dict(address=ETH)]:
            self.assertIn(b'No contract code', self.refused(*self.vault_args(**change)))
        for amount in [6, -1, '01', 2**256]:
            self.refused(*self.vault_args(amount))

        def changed(method, *args):
            result = self.rpc(method, *args)
            if method == 'eth_call' and args[0]['data'].startswith('0xef8b30f7'):
                self.rpc('evm_mine')
            return dict(result=result)

        with proxy(changed) as port:
            self.assertIn(b'block changed', self.refused(*self.vault_args(1, port)))

        def stale(method, *args):
            result = self.rpc(method, *args)
            if method == 'eth_getBlockByNumber' and args[0] == 'latest':
                result['timestamp'] = hex(int(time.time()) - 301)
            return dict(result=result)

        with proxy(stale) as port:
            self.assertIn(b'Stale', self.refused(*self.vault_args(port=port)))

    def test_vault_methods(self):
        self.start('eth', 'mainnet', 1)
        vault.install(self.rpc, ETH)
        overrides = {}

        def reply(method, *args):
            if method == 'eth_call':
                selector = args[0]['data'][:10]
                if selector in overrides:
                    return overrides[selector]
            return dict(result=self.rpc(method, *args))

        # Remove previewRedeem from the dispatch table so the call reverts on chain.
        self.rpc('anvil_setCode', uni.B, vault.code().replace('634cdad506', '63ffffffff'))
        self.rpc('evm_mine')
        self.assertIn(b'unsupported (previewRedeem)', self.ok(*self.vault_args()))
        vault.install(self.rpc, ETH)
        with proxy(reply) as port:
            overrides.update({'0xef8b30f7': dict(result='0x01'), '0x313ce567': dict(result=f'0x{256:064x}'),
                              '0x18160ddd': dict(result='0x' + '00' * 33), '0x01e1d114': dict(result=None)})
            out = self.ok(*self.vault_args(1, port))
            for method in [b'previewDeposit', b'decimals', b'totalSupply', b'totalAssets']:
                self.assertIn(b'unsupported (' + method + b')', out)
            self.assertNotIn(b'Estimated fee in shares', out)
            overrides.clear()
            high = 2**256 - 1
            overrides['0x4cdad506'] = dict(result=f'0x{high:064x}')
            overrides['0xc6e6f592'] = dict(result=f'0x{high:064x}')
            out = self.ok(*self.vault_args(0, port))
            self.assertIn(f'Preview exceeds conversion by {high} assets'.encode(), out)
            self.assertNotIn(b'Estimated fee in assets', out)
            self.assertIn(f'Estimated fee in shares: {high}'.encode(), out)
            overrides['0xd905777e'] = dict(result='0x')
            overrides['0x07a2d13a'] = dict(result='0x' + 'z' * 64)
            out = self.ok(*self.vault_args(port=port))
            self.assertIn(b'unsupported (maxRedeem)', out)
            self.assertIn(b'unsupported (convertToAssets)', out)
            self.assertNotIn(b'Estimated fee', out)
            overrides['0x402d267d'] = dict(result='0x')
            self.assertIn(b'unsupported (maxDeposit)', self.refused(*self.vault_args(1, port)))
            overrides['0x38d52e0f'] = dict(result='0x01')
            self.assertIn(b'unsupported (asset)', self.refused(*self.vault_args(port=port)))

    def vault_ready(self, chain='eth', net='mainnet', amount=100):
        if chain == 'base':
            self.base()
            self.install_oracle()
        else:
            self.start(chain, net, 998 if chain == 'hype' else 1)
        vault.install(self.rpc, ETH)
        self.sync()
        self.ok('evm-token', 'alice', self.port, 'usd', uni.A, '6')
        args = list(self.approve('grant', amount, uni.A, uni.B))
        args[-1] = hex(CAP * 200000)
        self.ok(*args)
        sent = self.submit(self.sign_item('grant', chain, net), plan='grant')
        self.assertIn(b'submitted', sent.stdout, sent.stderr)
        self.rpc('evm_mine')
        self.assertIn(b'allowance set', self.ok('evm-status', 'grant', self.port))
        self.sync()

    def vault_request(self, plan='rent', action='deposit', amount=100, port=None):
        return ('evm-vault-prepare', 'alice', port or self.port, plan, uni.B, uni.A, action, str(amount),
                hex(TIP), hex(CAP), hex(CAP * 500000))

    def vault_sign(self, plan='rent'):
        saved = self.plan(plan)
        flags = saved['signer']['sign'][1:-2]
        self.assertEqual(flags[4:8], ['--vault', uni.B, '--asset', uni.A])
        result = invoke(flags, saved['payload'].encode() + b'\n')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(b'There is no minimum', result.stderr)
        self.assertEqual(Account.recover_transaction(result.stdout.strip().decode()), ETH)
        return result.stdout

    def test_vault_settlement(self):
        self.vault_ready()
        calls = []

        def record(method, *args):
            if method in ('eth_getBalance', 'eth_call', 'eth_estimateGas', 'eth_getCode'):
                calls.append((method, *args))
            value = self.rpc(method, *args)
            if method != 'eth_sendRawTransaction':
                return dict(result=value)

        tag = dict(blockHash=self.rpc('eth_getBlockByNumber', 'latest', False)['hash'], requireCanonical=True)
        with proxy(record) as port:
            prepared = wallet(*self.args, *self.vault_request(port=port))
            self.assertIn(f'--vault {uni.B} --asset {uni.A}'.encode(), prepared.stderr)
            self.assertEqual(self.plan('rent')['payload'], prepared.stdout.decode().strip())
            self.assertTrue(prepared.stdout.startswith(b'vault:0x02'))
            self.assertTrue(calls and all(state == tag for _, _, state in calls))
            calls.clear()
            review = json.loads(view(*self.args, 'review', 'rent').stdout)['result']['vault']
            self.assertIn('Preparation estimate (output base units): 100', review)
            signed = self.vault_sign()
            altered = bytearray.fromhex(signed.decode().strip()[2:])
            altered[altered.index(bytes.fromhex(vault.deposit(ETH, 100)[2:])) + 67] ^= 1
            self.assertIn(b'modified', self.submit(('0x' + altered.hex()).encode()).stderr)
            sent = self.submit(signed, port)
            self.assertIn(b'submission unknown', sent.stdout, sent.stderr)
            self.assertIn(b'Saved preview: 100; fresh preview: 100', sent.stderr)
            self.assertTrue(calls and all(state == tag for _, _, state in calls))
            self.assertIn(vault.deposit(ETH, 100), [tx['data'] for method, tx, _ in calls if method == 'eth_call'])
        self.assertEqual(self.plan('rent')['state'], 'attempting')
        self.assertIn('pending', self.status())
        vault.configure(self.rpc, assets=2)
        status = self.status()
        for text in ('deposit complete', 'assets spent 100', 'shares received 50', 'preparation estimate 100',
                     '-50 (lower than the estimate)', 'Not final'):
            self.assertIn(text, status)
        self.assertEqual(status.count('block balances agree'), 2)
        self.assertIn('deposit complete', json.dumps(self.approval_result('rent')))
        self.sync()

        def limited(method, *args):
            if method == 'eth_call' and args[0]['data'].startswith('0xd905777e'):
                return dict(result=f'0x{24:064x}')
            return dict(result=self.rpc(method, *args))

        with proxy(limited) as port:
            self.assertIn(b'maxRedeem', self.refused(*self.vault_request('exit', 'redeem', 25, port)))
        self.ok(*self.vault_request('exit', 'redeem', 25))
        sent = self.submit(self.vault_sign('exit'), plan='exit')
        self.assertIn(b'submitted', sent.stdout, sent.stderr)
        vault.configure(self.rpc, assets=3)
        status = self.ok('evm-status', 'exit', self.port).decode()
        for text in ('redeem complete', 'shares spent 25', 'assets received 75', 'preparation estimate 50',
                     '+25 (higher than the estimate)'):
            self.assertIn(text, status)
        self.assertEqual(status.count('block balances agree'), 2)
        self.assertNotIn('return', status)
        self.assertIn('redeem complete', json.dumps(self.approval_result('exit')))

        def short_burn(method, *args):
            if method == 'eth_call':
                return dict(error={'code': -32000, 'message': 'state pruned'})
            value = self.rpc(method, *args)
            if method == 'eth_getTransactionReceipt':
                value['logs'][1]['data'] = f'0x{24:064x}'
            return dict(result=value)

        with proxy(short_burn) as port:
            status = self.ok('evm-status', 'exit', port)
        self.assertIn(b'redeem differs from signed terms', status)
        self.assertIn(b'shares spent 24, not the exact input 25', status)

    def test_vault_gate(self):
        self.vault_ready()
        for amount in (99, 101):
            self.assertIn(b'evm-approve', self.refused(*self.vault_request(amount=amount)))
        self.assertIn(b'Insufficient shares', self.refused(*self.vault_request(action='redeem')))
        vault.configure(self.rpc, cap=99)
        self.sync()
        self.assertIn(b'maxDeposit', self.refused(*self.vault_request()))
        vault.configure(self.rpc)
        self.sync()
        posts = []

        def intercept(method, *args):
            if method == 'eth_sendRawTransaction':
                posts.append(args)
            if method == 'eth_getBalance' and selector == 'eth':
                return dict(result=reply)
            if method == 'eth_call':
                data = args[0]['data']
                if data.startswith(selector):
                    return dict(result=reply)
            return dict(result=self.rpc(method, *args))

        with proxy(intercept) as port:
            for selector, reply, error in [('eth', '0x0', b'Insufficient ETH'),
                                           ('0x70a08231', f'0x{99:064x}', b'Insufficient asset balance'),
                                           ('0x6e553f65', '0x01', b'simulation output'),
                                           ('0xef8b30f7', '0x', b'Unsupported vault preview'),
                                           ('0x38d52e0f', '0x' + '11' * 32, b'Wrong vault asset')]:
                self.assertIn(error, self.refused(*self.vault_request(port=port)))
            self.ok(*self.vault_request())
            signed = self.vault_sign()
            for selector, reply, error in [('eth', '0x0', b'Insufficient ETH'),
                                           ('0x70a08231', f'0x{99:064x}', b'Insufficient asset balance'),
                                           ('0xdd62ed3e', '0x' + '00' * 32, b'evm-approve'),
                                           ('0x402d267d', '0x' + '00' * 32, b'maxDeposit'),
                                           ('0x6e553f65', '0x', b'simulation output')]:
                self.assertIn(error, self.submit(signed, port).stderr)
            selector = 'unused'
            vault.configure(self.rpc, assets=2)
            refused = self.submit(signed, port)
            self.assertIn(b'Saved preview: 100; fresh preview: 50', refused.stderr)
            self.assertIn(b'Prepare again', refused.stderr)
            self.assertFalse(posts)

    def test_vault_evidence(self):
        self.vault_ready()
        self.ok(*self.vault_request())
        self.assertIn(b'submitted', self.submit(self.vault_sign()).stdout)
        self.rpc('evm_mine')

        def altered(method, *args):
            if method == 'eth_call' and pruned:
                return dict(error={'code': -32000, 'message': 'state pruned'})
            value = self.rpc(method, *args)
            if method == 'eth_getTransactionReceipt':
                logs = value['logs']
                change(logs, logs[0], logs[1])
            return dict(result=value)

        pruned = False
        for change in [lambda logs, a, s: logs.clear(), lambda logs, a, s: logs.append(s),
                       lambda logs, a, s: s['topics'].__setitem__(2, '0x' + '00' * 12 + TO[2:]),
                       lambda logs, a, s: s['topics'].__setitem__(1, a['topics'][1]),
                       lambda logs, a, s: s.update(data='0x' + 'ff' * 32)]:
            with proxy(altered) as port:
                self.assertIn(b'deposit unknown', self.ok('evm-status', 'rent', port))
            self.assertNotIn('deposit complete', json.dumps(self.approval_result('rent')))
        pruned = True
        for change, reason in [(lambda logs, a, s: a.update(data=f'0x{99:064x}'), b'deposit differs from signed terms'),
                               (lambda logs, a, s: s.update(data='0x' + '00' * 32), b'deposit complete')]:
            with proxy(altered) as port:
                status = self.ok('evm-status', 'rent', port)
            self.assertIn(reason, status)
            self.assertIn(b'balances unavailable', status)

    def test_vault_replacement(self):
        self.vault_ready()
        self.ok(*self.vault_request())
        self.assertIn(b'submitted', self.submit(self.vault_sign()).stdout)
        self.ok('evm-speed-up', 'rent', self.port, 'fast', hex(2 * TIP), hex(2 * CAP), hex(CAP * 1000000))
        self.assertIn(b'submitted', self.submit(self.vault_sign('fast'), plan='fast').stdout)
        self.rpc('evm_mine')
        self.assertIn('vault request replaced by plan fast; deposit complete', self.status())
        self.sync()
        self.ok(*self.vault_request('exit', 'redeem'))
        self.assertIn(b'submitted', self.submit(self.vault_sign('exit'), plan='exit').stdout)
        vault.configure(self.rpc, paused=True)
        self.assertIn(b'redeem reverted', self.ok('evm-status', 'exit', self.port))
        vault.configure(self.rpc)
        self.sync()
        self.ok(*self.vault_request('again', 'redeem'))
        self.assertIn(b'submitted', self.submit(self.vault_sign('again'), plan='again').stdout)
        self.ok('evm-cancel', 'again', self.port, 'stop', hex(TIP * 2), hex(CAP * 2), hex(CAP * 42000))
        sent = self.submit(self.sign_item('stop', 'eth', 'mainnet'), plan='stop')
        self.assertIn(b'submitted', sent.stdout, sent.stderr)
        self.rpc('evm_mine')
        self.assertIn(b'vault request replaced by plan stop', self.ok('evm-status', 'again', self.port))

    def vault_network(self, chain, net):
        self.vault_ready(chain, net)
        payload = self.ok(*self.vault_request()).splitlines()[0]
        if chain == 'base':
            size = len(bytes.fromhex(payload.decode().split('0x')[1]))
            self.assertIn(f'0xf1c7a58b{size:064x}', [data for data, _ in self.calls])
            self.assertIn('baseFeeEstimate', json.loads(view(*self.args, 'review', 'rent').stdout)['result'])
        sent = self.submit(self.vault_sign())
        self.assertIn(b'submitted', sent.stdout, sent.stderr)
        self.rpc('evm_mine')
        self.assertIn('deposit complete', self.status())

    def test_base_vault(self):
        self.vault_network('base', 'mainnet')

    def test_hyper_vault(self):
        self.vault_network('hype', 'testnet')

    def test_vault_base(self):
        self.base()
        vault.install(self.rpc, ETH)
        self.assertIn(b'base:mainnet', self.ok(*self.vault_args(1)))

    def test_vault_hyper(self):
        self.start('hype', 'testnet', 998)
        vault.install(self.rpc, ETH)
        self.vault_read(1, 0, 0, 10**26)

        def latest_only(method, *args):
            if method == 'eth_getCode' and isinstance(args[1], dict):
                return dict(error={'code': -32602, 'message': 'latest only'})
            return dict(result=self.rpc(method, *args))

        with proxy(latest_only) as port:
            self.refused(*self.vault_args(port=port))

    def test_swap_quote(self):
        self.start('eth', 'mainnet', 1)
        pool = uni.Pool(self.rpc, ETH)
        for a, b, sa, sb, amount, bps in [(uni.A, uni.B, 6, 18, 1234567, 37), (uni.B, uni.A, 18, 6, 10**18, 500)]:
            name = f'offer{bps}'
            head = self.rpc('eth_getBlockByNumber', 'latest', False)
            tag = dict(blockHash=head['hash'], requireCanonical=True)
            seen = []

            def record(method, *args):
                if method in ('eth_call', 'eth_getCode'):
                    seen.append((method, *args))
                return dict(result=self.rpc(method, *args))

            with proxy(record) as port:
                output = self.ok(*self.swap_args(name, a, b, amount=amount, bps=bps, port=port)).decode()
            self.assertTrue(all(state == tag for _, _, state in seen))
            self.assertIn(('eth_call', dict(to=uni.FACTORY, data=pool.lookup(a, b)), tag), seen)
            request = pool.quote(a, b, amount)
            self.assertIn(('eth_call', dict(to=uni.QUOTER, data=request), tag), seen)
            quote = int(pool.read(uni.QUOTER, request, head['number'])[:66], 16)
            minimum = (quote * (10000 - bps) + 9999) // 10000
            stamp = int(head['timestamp'], 16)
            deadline = stamp + 900
            row = self.quotes()[name]
            self.assertEqual(row, dict(name='alice', id=name, domain='eth:mainnet', genesis=self.root,
                                       block=head['hash'], height=str(int(head['number'], 16)), block_time=str(stamp),
                                       account=ETH.lower(), token_in=a, token_out=b, decimals_in=str(sa), decimals_out=str(sb),
                                       fee=str(uni.FEE), pool=pool.address, amount_in=str(amount), quote=str(quote),
                                       bps=str(bps), minimum=str(minimum), deadline=str(deadline)))
            for text in [f'You send exactly {amount} base units of {a}', f'You receive at least {minimum} base units of {b}',
                         'or the swap fails', 'not checked against another market', 'Pool fee: 3000 per million',
                         time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime(deadline)), ETH.lower(), pool.address]:
                self.assertIn(text, output)
            self.assertIn(b'ID already used', self.refused(*self.swap_args(name, b, a, amount=amount, bps=bps)))
            self.assertEqual(self.quotes()[name], row)
            before = pool.balance(a), pool.balance(b)
            pool.approve(a, uni.ROUTER, amount)
            pool.send(uni.ROUTER, pool.swap(a, b, amount, minimum, deadline))
            self.assertEqual((pool.balance(a), pool.balance(b)), (before[0] - amount, before[1] + quote))

    def test_swap_refusals(self):
        self.start('eth', 'mainnet', 1)
        pool = uni.Pool(self.rpc, ETH)
        for change in [dict(a=uni.B), dict(fee=42), dict(fee=500), dict(amount=0), dict(amount=2**256),
                       dict(bps=501), dict(bps=-1), dict(bps='0.5'), dict(seconds=0), dict(seconds=86401)]:
            self.refused(*self.swap_args(**change))
        good = pool.read(uni.QUOTER, pool.quote(uni.A, uni.B, 10**12))
        for bad in [good[:-2], good + '00', good[:-1] + 'z', '0x' + '00' * 32 + good[66:],
                    good[:66] + '1' + good[67:], good[:130] + '1' + good[131:]]:
            with proxy(lambda method, *args: dict(result=bad if method == 'eth_call' and args[0]['to'] == uni.QUOTER
                                                   else self.rpc(method, *args))) as port:
                self.assertIn(b'quote', self.refused(*self.swap_args(port=port)))
        for target in [uni.A, uni.B, uni.FACTORY, uni.QUOTER, uni.ROUTER, pool.address]:
            with proxy(lambda method, *args: dict(result='0x' if method == 'eth_getCode' and args[0] == target
                                                   else self.rpc(method, *args))) as port:
                self.assertIn(b'No contract code', self.refused(*self.swap_args(port=port)))

        for target, error in [(uni.ROUTER, b'router factory'), (pool.address, b'pool tokens')]:
            with proxy(lambda method, *args: dict(result='0x' + '00' * 32 if method == 'eth_call' and args[0]['to'] == target
                                                   else self.rpc(method, *args))) as port:
                self.assertIn(error, self.refused(*self.swap_args(port=port)))

        def changed(method, *args):
            value = self.rpc(method, *args)
            if method == 'eth_call' and args[0]['to'] == uni.QUOTER:
                self.rpc('evm_mine')
            return dict(result=value)

        with proxy(changed) as port:
            self.assertIn(b'block changed', self.refused(*self.swap_args(port=port)))
        with proxy(lambda method, *args: dict(result='0x2' if method == 'eth_chainId' else self.rpc(method, *args))) as port:
            self.assertIn(b'chain ID', self.refused(*self.swap_args(port=port)))

        def stale(method, *args):
            value = self.rpc(method, *args)
            if method == 'eth_getBlockByNumber' and args[0] == 'latest':
                value['timestamp'] = hex(int(time.time()) - 301)
            return dict(result=value)

        with proxy(stale) as port:
            self.assertIn(b'Stale', self.refused(*self.swap_args(port=port)))
        self.assertEqual(self.quotes(), {})
        for quote, bps in [(1, 1), (2**256 - 1, 0), (2**256 - 1, 499)]:
            raw = f'0x{quote:064x}' + good[66:]
            with proxy(lambda method, *args: dict(result=raw if method == 'eth_call' and args[0]['to'] == uni.QUOTER
                                                   else self.rpc(method, *args))) as port:
                self.ok(*self.swap_args(str(bps), bps=bps, port=port))
            self.assertEqual(int(self.quotes()[str(bps)]['minimum']), (quote * (10000 - bps) + 9999) // 10000)

    def test_swap_networks(self):
        self.start('eth', 'sepolia', 11155111)
        for chain, net in [('eth', 'sepolia'), ('base', 'mainnet'), ('hype', 'mainnet')]:
            if chain != 'eth':
                self.ok('create', chain, chain, '--network', net, ETH, '--path', PATH)
            args = list(self.swap_args())
            args[1] = 'alice' if chain == 'eth' else chain
            self.assertIn(b'Ethereum mainnet', self.refused(*args))
        self.assertEqual(self.quotes(), {})

    def test_hyper_deposit(self):
        self.start('hype', 'testnet', 998)
        system = '0x' + '22' * 20
        amount = 10**18
        fees = (hex(TIP), hex(CAP), hex(CAP * 50000))
        deposit = ('hyper-deposit', 'alice', self.port, 'rent')
        for value in (0, amount + 1):
            self.assertIn(b'burn the remainder', self.refused(*deposit, hex(value), *fees))
        self.assertIn(b'Missing HyperCore', self.refused(*deposit, hex(amount), *fees))
        for address in (system, TO):
            # LOG1 with the call value as its topic and no data.
            self.rpc('anvil_setCode', address, '0x3460006000a100')
        self.rpc('evm_mine')
        self.sync()
        for address, reason in [(TO, b'Unexpected recipient code'), (system, b'Use hyper-deposit')]:
            self.assertIn(reason, self.refused('evm-prepare', *deposit[1:], address, hex(amount), *fees))
        unsigned = self.ok(*deposit, hex(amount), *fees)
        faster = self.ok('evm-speed-up', 'rent', self.port, 'faster', hex(2 * TIP), hex(2 * CAP), hex(2 * CAP * 50000))
        fields = rlp.decode(bytes.fromhex(unsigned.decode()[4:]))
        fields[2:4] = [2 * TIP, 2 * CAP]
        gas = int.from_bytes(fields[4])
        preview = self.preview(gas=gas)
        self.assertEqual(self.preview('faster', gas, 2 * CAP), preview)
        before = self.balances(system)
        self.assertEqual(faster.strip(), b'0x02' + rlp.encode(fields).hex().encode())
        cancel = self.ok('evm-cancel', 'rent', self.port, 'stop', hex(3 * TIP), hex(3 * CAP), hex(3 * CAP * 21000))
        stop = invoke(['hype', 'sign', '--network', 'testnet'], cancel)
        self.assertEqual(stop.returncode, 0, stop.stderr)
        self.assertIn(b'Sends no funds', stop.stderr)
        self.assertNotIn(b'HyperCore spot account', stop.stderr)
        signed = invoke(['hype', 'sign', '--network', 'testnet'], unsigned)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        self.assertIn(f'HyperCore spot account of the signing address: {ETH}'.encode(), signed.stderr)
        sent = self.submit(signed.stdout)
        self.assertEqual(sent.returncode, 0, sent.stderr)
        self.rpc('evm_mine')
        txid = sent.stdout.decode().split()[0]
        self.assertIn(txid + ' confirmed at ', self.status())
        receipt = self.rpc('eth_getTransactionReceipt', txid)
        self.assertGreater(int(receipt['gasUsed'], 16), 21000)
        self.assertEqual(receipt['to'], system)
        self.compare(preview, receipt, before, system)
        self.assertEqual(int(receipt['logs'][0]['topics'][0], 16), amount)
        winner = self.ok('evm-status', 'rent', self.port)
        self.assertIn(b'plan rent', winner)
        self.assertEqual(self.ok('evm-status', 'faster', self.port), winner)
        plan = self.plan('stop')
        self.assertEqual(plan['state'], 'prepared')
        denied = subprocess.run([BINARY.with_name('sigmoid-wallet'), *self.args, 'submit-plan', '1', 'stop',
                                 plan['identity'], 'alice', 'testnet', self.port],
                                capture_output=True, input=stop.stdout, timeout=20)
        self.assertNotEqual(denied.returncode, 0)
        self.assertEqual(json.loads(denied.stdout)['error']['message'], winner.decode().strip())
        self.assertEqual(self.submit(stop.stdout, plan='stop').stdout, winner)
        self.assertEqual(self.ok('evm-status', 'stop', self.port), winner)
        self.assertFalse(self.plan('stop')['confirmed'])
        self.assertIn(b'already confirmed', self.refused('evm-speed-up', 'rent', self.port, 'third',
                      hex(3 * TIP), hex(3 * CAP), hex(3 * CAP * 50000)))

    def test_eth_refuses_deposit(self):
        self.start('eth', 'sepolia', 11155111)
        self.assertIn(b'requires a hype profile', self.refused(
            'hyper-deposit', 'alice', self.port, 'rent', hex(10**10), hex(TIP), hex(CAP), hex(CAP * 50000)))

    def test_existing_account(self):
        self.start('eth', 'sepolia', 11155111)
        self.rpc('anvil_setBalance', TO, '0x1')
        self.rpc('evm_mine')
        self.sync()
        unsigned = self.ok(*self.prepare())
        signed = invoke(['eth', 'sign', '--network', 'sepolia'], unsigned)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        self.assertIn(b'Gas limit: 21000\n', signed.stderr)
        self.assertEqual(int.from_bytes(rlp.decode(bytes.fromhex(signed.stdout.decode()[4:]))[4]), 21000)

    def test_fresh_account(self):
        self.start('eth', 'sepolia', 11155111)
        gas = 207391
        budget = CAP * gas
        self.rpc('anvil_setBalance', ETH, hex(VALUE + budget))
        self.rpc('evm_mine')
        self.sync()
        block = self.rpc('eth_getBlockByNumber', 'latest', False)['hash']
        calls = []

        def replay(method, *params):
            if method in ('eth_estimateGas', 'eth_call'):
                calls.append((method, *params))
                if method == reject:
                    return {'error': {'code': -32000, 'message': 'untrusted node text'}}
                if method == 'eth_estimateGas':
                    return {'result': hex(estimate)}
            return {'result': self.rpc(method, *params)}

        with proxy(replay) as port:
            def plan(limit=budget):
                return ('evm-prepare', 'alice', port, *self.prepare(budget=limit)[3:])

            reject = None
            estimate = 2**24
            self.assertIn(b'Insufficient balance for value and gas', self.refused(*plan(CAP * estimate)))
            for estimate in (2**24 + 1, 2**256 - 1):
                self.assertIn(b'cap of 16777216', self.refused(*plan()))
            estimate, reject = 12000, 'eth_call'
            self.assertIn(b'Simulation failed at gas limit 21000', self.refused(*plan()))
            estimate = gas
            for reject, msg in [('eth_estimateGas', b'Gas estimation failed at limit 16777216'),
                                ('eth_call', b'Simulation failed at gas limit 207391')]:
                error = self.refused(*plan())
                self.assertIn(msg, error)
                self.assertNotIn(b'untrusted node text', error)
            reject = None
            error = self.refused(*plan(budget - 1))
            self.assertIn(f'{gas} gas needs a maximum fee of {budget} wei; budget {budget - 1} wei'.encode(), error)
            calls.clear()
            unsigned = self.ok(*plan())
        pin = dict(blockHash=block, requireCanonical=True)
        fields = {'from': ETH.lower(), 'to': TO, 'value': hex(VALUE),
                  'maxFeePerGas': hex(CAP), 'maxPriorityFeePerGas': hex(TIP)}
        self.assertEqual(calls, [('eth_estimateGas', dict(fields, gas=hex(2**24)), pin),
                                 ('eth_call', dict(fields, gas=hex(gas)), pin)])
        signed = invoke(['eth', 'sign', '--network', 'sepolia'], unsigned)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        self.assertIn(f'Gas limit: {gas}\n'.encode(), signed.stderr)
        self.assertIn(f'Total fee bound: {budget} wei\n'.encode(), signed.stderr)
        self.check_payment(signed.stdout, gas, TO)
        self.assertEqual(int(self.rpc('eth_getBalance', TO, 'latest'), 16), VALUE)

    destinations = [TO, '0x' + '34' * 20, '0x' + '56' * 20]
    amounts = [20 * 10**18 + 1, 10**18, 3]
    batch_fee = 63000 * CAP

    def batch(self, rows=None, cap=batch_fee, port=None, batch='pay'):
        path = Path(self.args[1]).with_suffix('.csv')
        if rows is None:
            rows = list(zip(self.destinations, ('20.000000000000000001', '1', '0.000000000000000003'),
                            ('rent', 'food', 'gas')))
        path.write_text('address,amount,reference\r\n' + ''.join(','.join(r) + '\r\n' for r in rows))
        return ('evm-prepare', 'alice', port or self.port, batch, '--batch', str(path), hex(TIP), hex(CAP), hex(cap))

    def progress(self, confirmed, failed=0):
        doc = json.loads(view(*self.args, 'reconcile', 'pay').stdout)
        self.assertTrue(doc['ok'], doc)
        self.assertEqual(json.loads(self.ok('reconcile', 'pay')), doc)
        result = doc['result']
        self.assertFalse(result['atomic'])
        total = sum(self.amounts)
        self.assertEqual([int(result[key]) for key in ('requested', 'confirmed', 'pending', 'failed', 'fee', 'cap')],
                         [total, confirmed, total - confirmed - failed, failed, self.batch_fee, self.batch_fee])
        self.assertEqual([(r['reference'], r['address'], int(r['wei']), r['plan'], int(r['nonce'])) for r in result['rows']],
                         list(zip(('rent', 'food', 'gas'), self.destinations, self.amounts, ('pay-1', 'pay-2', 'pay-3'), range(3))))
        return result['rows']

    def sign_item(self, name, chain='eth', net='sepolia'):
        result = invoke([chain, 'sign', '--network', net], self.plan(name)['payload'].encode() + b'\n')
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout

    def batch_balances(self, amounts):
        self.assertEqual([int(self.rpc('eth_getBalance', address, 'latest'), 16)
                          for address in self.destinations], amounts)

    def test_batch_full(self):
        self.start('eth', 'sepolia', 11155111)
        self.ok(*self.batch())
        for i in range(1, 4):
            name = f'pay-{i}'
            review = json.loads(view(*self.args, 'review', name).stdout)['result']
            self.assertEqual(review['fee']['cap'], str(CAP * 21000))
            self.assertIn(b'submitted', self.submit(self.sign_item(name), plan=name).stdout)
        self.rpc('evm_mine')
        for i in range(1, 4):
            self.assertIn(b'confirmed', self.ok('evm-status', f'pay-{i}', self.port))
        self.progress(sum(self.amounts))
        self.batch_balances(self.amounts)

    def test_batch_resume(self):
        self.start('eth', 'sepolia', 11155111)
        self.assertIn(b'Not atomic', self.ok(*self.batch()))
        self.assertEqual([r['state'] for r in self.progress(0)], ['prepared'] * 3)
        first, second, third = [self.sign_item(f'pay-{i}') for i in range(1, 4)]
        Account.enable_unaudited_hdwallet_features()
        signer = Account.from_mnemonic(PHRASE, account_path=PATH)
        expected = signer.sign_transaction(dict(type=2, chainId=11155111, nonce=0, gas=21000, to=TO,
            value=self.amounts[0], maxFeePerGas=CAP, maxPriorityFeePerGas=TIP))
        self.assertEqual(bytes.fromhex(first.decode().strip()[2:]), expected.raw_transaction)
        self.assertIn(b'nonce conflict', self.submit(second, plan='pay-2').stdout)
        self.assertEqual(self.rpc('eth_getTransactionCount', ETH, 'pending'), '0x0')
        posts = []

        def drop(method, *args):
            result = self.rpc(method, *args)
            if method == 'eth_sendRawTransaction':
                posts.append(result)
                return None
            return {'result': result}

        with proxy(drop) as port:
            self.assertNotEqual(self.submit(first, port, 'pay-1').returncode, 0)
            self.assertIn(b'pending', self.submit(first, port, 'pay-1').stdout)
            self.assertEqual(len(posts), 1)
        self.assertIn(b'submitted', self.submit(second, plan='pay-2').stdout)
        self.rpc('evm_mine')
        for plan in ('pay-1', 'pay-2'):
            self.assertIn(b'confirmed', self.ok('evm-status', plan, self.port))
        self.progress(sum(self.amounts[:2]))
        self.batch_balances(self.amounts[:2] + [0])
        self.refused(*self.batch())
        self.assertIn(b'confirmed', self.submit(second, plan='pay-2').stdout)
        self.assertIn(b'submitted', self.submit(third, plan='pay-3').stdout)
        self.rpc('evm_mine')
        self.assertIn(b'confirmed', self.submit(third, plan='pay-3').stdout)
        self.progress(sum(self.amounts))
        self.batch_balances(self.amounts)
        with sqlite3.connect(self.args[1]) as db:
            db.execute("UPDATE batches SET csv=replace(csv,',1,food',',2,food')")
        self.assertFalse(json.loads(view(*self.args, 'reconcile', 'pay').stdout)['ok'])
        with sqlite3.connect(self.args[1]) as db:
            db.execute("UPDATE batches SET csv=replace(csv,',2,food',',1,food')")
            db.execute("UPDATE evm_plans SET raw=(SELECT raw FROM evm_plans WHERE id='pay-3') WHERE id='pay-2'")
        self.assertFalse(json.loads(view(*self.args, 'reconcile', 'pay').stdout)['ok'])

    def test_batch_cancel(self):
        self.start('hype', 'testnet', 998)
        self.ok(*self.batch())

        def send(plan, port=None):
            return self.submit(self.sign_item(plan, 'hype', 'testnet'), port, plan)

        self.assertIn(b'submitted', send('pay-1').stdout)
        self.assertIn(b'nonce conflict', send('pay-2').stdout)
        self.rpc('evm_mine')
        self.ok('evm-status', 'pay-1', self.port)

        def reject(method, *args):
            if method == 'eth_sendRawTransaction':
                return {'error': {'code': -32000, 'message': 'underpriced'}}
            return {'result': self.rpc(method, *args)}

        with proxy(reject) as port:
            self.assertNotEqual(send('pay-2', port).returncode, 0)
        self.assertIn(b'missing', self.ok('evm-status', 'pay-2', self.port))
        self.assertIn(b'nonce conflict', send('pay-3').stdout)
        self.ok('evm-cancel', 'pay-2', self.port, 'stop', hex(TIP * 2), hex(CAP * 2), hex(CAP * 42000))
        self.assertIn(b'submitted', send('stop').stdout)
        self.rpc('evm_mine')
        self.assertIn(b'plan stop', self.ok('evm-status', 'pay-2', self.port))
        row = self.progress(self.amounts[0], self.amounts[1])[1]
        self.assertEqual((row['active_plan'], row['kind'], row['state']), ('stop', 'cancellation', 'cancelled'))
        self.assertIn(b'submitted', send('pay-3').stdout)
        self.rpc('evm_mine')
        self.ok('evm-status', 'pay-3', self.port)
        self.progress(self.amounts[0] + 3, self.amounts[1])
        self.batch_balances([self.amounts[0], 0, 3])

    def test_batch_refusals(self):
        self.start('eth', 'sepolia', 11155111)

        def snapshot():
            with sqlite3.connect(self.args[1]) as db:
                return list(db.iterdump())

        def refused(reason, *args, **kwargs):
            before = snapshot()
            self.assertIn(reason, self.refused(*self.batch(*args, **kwargs)))
            self.assertEqual(before, snapshot())

        first = (TO, '1', 'one')
        refused(b'Row 3', [first, ('bad', '1', 'last')])
        refused(b'duplicate', [('0x' + 'ab' * 20, '1.0', 'one'), ('0x' + 'AB' * 20, '1', '')])
        refused(b'Row 2', [(TO, '0.0000000000000000001', 'x')])
        refused(b'Row 2', [(TO, '0', 'x')])
        refused(b'Row 130', [(TO, '1', str(i)) for i in range(129)])
        refused(b'24 KiB', [(TO, '1', 'x' * 24576)])
        refused(b'aggregate', cap=self.batch_fee - 1)
        refused(b'Insufficient', [(TO, '700000', 'one'), (TO, '700000', 'two')])
        self.rpc('anvil_setBalance', ETH, hex(2**256 - 1))
        self.rpc('evm_mine')
        self.sync()
        whole, frac = divmod(2**255, 10**18)
        refused(b'Insufficient', [(TO, f'{whole}.{frac:018}', label) for label in ('one', 'two')])
        self.ok(*self.prepare(plan='pay-2'))
        refused(b'Nonce already reserved', batch='another')
        signed = self.sign_item('pay-2')
        self.assertIn(b'submitted', self.submit(signed, plan='pay-2').stdout)
        refused(b'Nonce already reserved', batch='pending')
        self.rpc('anvil_dropAllTransactions')
        self.rpc('anvil_setNonce', ETH, '0x1')
        self.rpc('evm_mine')
        self.sync()
        refused(b'Plan name already in use')
        self.rpc('anvil_setNonce', ETH, hex(2**64 - 2))
        self.rpc('evm_mine')
        self.sync()
        refused(b'EIP-2681', batch='limit')

    def payment(self, chain, net, identity):
        self.start(chain, net, identity)
        self.refused(*self.prepare(budget=CAP * 21000 - 1))
        self.refused(*self.prepare(value=VALUE + 1))
        maximum = 2**256 - 1
        self.refused(*self.prepare(value=maximum))
        self.refused(*self.prepare(budget=maximum)[:-2], hex(maximum), hex(maximum))
        unsigned = self.ok(*self.prepare())
        self.refused(*self.prepare(plan='duplicate'))
        fields = [identity, 0, TIP, CAP, 21000, bytes.fromhex(TO[2:]), VALUE, b'', []]
        self.assertEqual(unsigned.strip(), b'0x02' + rlp.encode(fields).hex().encode())
        args = [chain, 'sign', '--network', net]
        fields[6] -= 1
        check_substitution(self, args, unsigned, b'0x02' + rlp.encode(fields).hex().encode())
        result = invoke(args, unsigned)
        self.assertEqual(result.returncode, 0, result.stderr)
        Account.enable_unaudited_hdwallet_features()
        signer = Account.from_mnemonic(PHRASE, account_path=PATH)
        expected = signer.sign_transaction(dict(type=2, chainId=identity, nonce=0, gas=21000, to=TO,
            value=VALUE, maxFeePerGas=CAP, maxPriorityFeePerGas=TIP))
        self.assertEqual(bytes.fromhex(result.stdout.decode().strip()[2:]), expected.raw_transaction)
        self.assertEqual(self.rpc('eth_getTransactionCount', ETH, 'pending'), '0x0')
        return result.stdout

    def plan(self, name):
        doc = json.loads(view(*self.args, 'plan', name).stdout)
        self.assertTrue(doc['ok'], doc)
        return doc['result']

    def lifecycle(self, chain, net, identity):
        signed = self.payment(chain, net, identity)
        raw = bytes.fromhex(signed.decode().strip()[2:])
        txid = '0x' + keccak(raw).hex()
        changed = rlp.decode(raw[1:])
        changed[5] = b'\x23' * 20
        self.assertNotEqual(self.submit(b'0x02' + rlp.encode(changed).hex().encode()).returncode, 0)
        wrong = Account.from_key(b'\x11' * 32).sign_transaction(dict(type=2, chainId=identity, nonce=0,
            gas=21000, to=TO, value=VALUE, maxFeePerGas=CAP, maxPriorityFeePerGas=TIP))
        self.assertNotEqual(self.submit(b'0x' + wrong.raw_transaction.hex().encode()).returncode, 0)
        snap = self.rpc('evm_snapshot')
        calls = []

        def drop(method, *params):
            result = self.rpc(method, *params)
            if method == 'eth_sendRawTransaction':
                calls.append(result)
                return None
            return {'result': result}

        with proxy(drop) as port:
            lost = self.submit(signed, port)
            self.assertNotEqual(lost.returncode, 0, lost)
            self.assertEqual(self.status(), txid + ' pending')
            retry = self.submit(signed, port)
            self.assertEqual(retry.stdout.decode().strip(), txid + ' pending', retry.stderr)
            self.assertEqual(calls, [txid])
        self.rpc('evm_mine')
        self.assertTrue(self.status().startswith(txid + ' confirmed at 1 '))
        self.assertEqual(int(self.rpc('eth_getBalance', TO, 'latest'), 16), VALUE)
        history = self.sync()
        self.assertIn(txid.encode(), history)
        original = self.args
        self.args = ('--db', original[1] + '.restored')
        self.ok('create', 'alice', chain, '--network', net, ETH, '--path', PATH)
        self.assertEqual(self.sync(), history)
        self.args = original
        self.assertTrue(self.rpc('evm_revert', snap))
        self.assertNotIn('confirmed', self.status())
        self.assertNotIn(txid.encode(), self.sync())
        self.rpc('anvil_dropAllTransactions')
        caveat = '; pending pool unknown' if chain == 'hype' else ''
        self.assertEqual(self.status(), txid + ' missing' + caveat)
        self.assertEqual(self.rpc('eth_getBlockByNumber', 'pending', False)['transactions'], [])
        self.assertEqual(self.submit(signed).stdout.decode().strip(), txid + ' submitted')
        self.assertEqual(self.rpc('eth_getRawTransactionByHash', txid), '0x' + raw.hex())

    def speed_up(self, original, gas):
        args = ['eth', 'sign', '--network', 'sepolia']
        signed = invoke(args, original)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        first = self.submit(signed.stdout)
        self.assertTrue(first.stdout.endswith(b' submitted\n'), first.stderr)
        tip, price = TIP * 11 // 10, CAP * 11 // 10
        cmd = ('evm-speed-up', 'rent', self.port, 'faster')
        fees = (hex(tip), hex(price), hex(price * gas))
        for low in [(hex(tip - 1), *fees[1:]), (fees[0], hex(price - 1), fees[2])]:
            self.assertIn(b'10%', self.refused(*cmd, *low))
        self.assertIn(b'budget', self.refused(*cmd, *fees[:2], hex(price * gas - 1)))
        self.assertIn(b'budget', self.refused(*cmd, hex(tip), hex(2**256 - 1), hex(2**256 - 1)))
        self.assertIn(b'No plan', self.refused(cmd[0], 'unknown', *cmd[2:], *fees))
        faster = self.ok(*cmd, *fees)
        prefix = b'erc20:0x02' if original.startswith(b'erc20:') else b'0x02'
        fields = rlp.decode(bytes.fromhex(original.removeprefix(prefix).decode()))
        fields[2:4] = [tip, price]
        self.assertEqual(faster.strip(), prefix + rlp.encode(fields).hex().encode())
        self.assertIn(b'original plan', self.refused(cmd[0], 'faster', self.port, 'third', *fees))
        self.assertIn(b'10%', self.refused(*cmd[:3], 'third', *fees))
        check_substitution(self, args, original, faster)
        replacement = invoke(args, faster)
        self.assertEqual(replacement.returncode, 0, replacement.stderr)
        self.assertIn(f'Total fee bound: {price * gas} wei'.encode(), replacement.stderr)
        self.assertNotEqual(self.submit(signed.stdout, plan='faster').returncode, 0)
        posts = []

        def drop(method, *params):
            result = self.rpc(method, *params)
            if method == 'eth_sendRawTransaction':
                posts.append(result)
                return None
            return {'result': result}

        with proxy(drop) as port:
            lost = self.submit(replacement.stdout, port, 'faster')
            self.assertNotEqual(lost.returncode, 0, lost)
            retry = self.submit(replacement.stdout, port, 'faster')
            self.assertTrue(retry.stdout.endswith(b' pending\n'), retry)
            self.assertEqual(posts, [retry.stdout.split()[0].decode()])
        self.rpc('evm_mine')
        self.assertIn(posts[0].encode() + b' confirmed at ', self.ok('evm-status', 'faster', self.port))
        conflict = self.ok('evm-status', 'faster', self.port)
        self.assertIn(b'plan faster', conflict)
        self.assertEqual(self.ok('evm-status', 'rent', self.port), conflict)
        self.assertEqual(self.submit(signed.stdout).stdout, conflict)
        self.assertIn(b'Stale nonce', self.refused(*cmd[:3], 'third', hex(2 * tip), hex(2 * price), hex(2 * price * gas)))

    def test_native_speed_up(self):
        self.start('eth', 'sepolia', 11155111)
        original = self.ok(*self.prepare())
        self.assertIn(b'Insufficient balance', self.refused('evm-speed-up', 'rent', self.port, 'faster',
                      hex(2 * TIP), hex(2 * CAP), hex(2 * CAP * 21000)))
        self.rpc('anvil_setBalance', ETH, hex(VALUE + 2 * CAP * 21000))
        self.rpc('evm_mine')
        self.speed_up(original, 21000)
        self.assertEqual(int(self.rpc('eth_getBalance', TO, 'latest'), 16), VALUE)

    def token_plan(self):
        self.start('eth', 'sepolia', 11155111)
        # Return one for balance queries. Record the transfer amount and return true.
        self.rpc('anvil_setCode', TO, '0x60003560e01c63a9059cbb14601957600160005260206000f35b602435600055600160005260206000f3')
        self.rpc('evm_mine')
        self.sync()
        self.ok('evm-token', 'alice', self.port, 'coin', TO, '-')
        return self.ok('evm-token-prepare', 'alice', self.port, 'rent', 'coin', ETH,
                       '0x1', hex(TIP), hex(CAP), hex(CAP * 100000))

    def test_token_speed_up(self):
        self.speed_up(self.token_plan(), 100000)
        self.assertEqual(int(self.rpc('eth_getStorageAt', TO, '0x0', 'latest'), 16), 1)

    def cancellation(self, original):
        args = ['eth', 'sign', '--network', 'sepolia']
        signed = invoke(args, original)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        first = self.submit(signed.stdout)
        self.assertTrue(first.stdout.endswith(b' submitted\n'), first.stderr)
        cmd = ('evm-cancel', 'rent', self.port, 'stop')
        tip, cap = TIP * 11 // 10, CAP * 11 // 10
        fees = hex(tip), hex(cap), hex(cap * 21000)
        self.assertIn(b'10%', self.refused(*cmd, hex(tip - 1), *fees[1:]))
        self.assertIn(b'budget', self.refused(*cmd, *fees[:2], hex(cap * 21000 - 1)))
        result = wallet(*self.args, *cmd, *fees)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(b'Cancellation of plan rent is not guaranteed', result.stderr)
        self.assertIn(b'you pay its fee', result.stderr)
        fields = [11155111, 0, tip, cap, 21000, bytes.fromhex(ETH[2:]), 0, b'', []]
        self.assertEqual(result.stdout.strip(), b'0x02' + rlp.encode(fields).hex().encode())
        self.assertIn(b'10%', self.refused('evm-speed-up', 'rent', self.port, 'again', *fees))
        wrong = invoke([*args, '--path', "m/44'/60'/0'/0/1"], result.stdout)
        self.assertEqual(wrong.returncode, 0, wrong.stderr)
        self.assertIn(b'Wrong signer', self.submit(wrong.stdout, plan='stop').stderr)
        stop = invoke(args, result.stdout)
        self.assertEqual(stop.returncode, 0, stop.stderr)
        preview = self.preview('stop', cap=cap)
        before = int(self.rpc('eth_getBalance', ETH, 'latest'), 16)
        sent = self.submit(stop.stdout, plan='stop')
        self.assertTrue(sent.stdout.endswith(b' submitted\n'), sent.stderr)
        self.rpc('evm_mine')
        txid = sent.stdout.split()[0]
        self.assertIn(txid + b' confirmed at ', self.ok('evm-status', 'stop', self.port))
        receipt = self.rpc('eth_getTransactionReceipt', txid.decode())
        fee = int(receipt['gasUsed'], 16) * int(receipt['effectiveGasPrice'], 16)
        self.assertGreater(fee, 0)
        self.compare(preview, receipt, [before])
        self.assertEqual(int(self.rpc('eth_getBalance', ETH, 'latest'), 16), before - fee)
        conflict = self.ok('evm-status', 'stop', self.port)
        self.assertIn(b'plan stop', conflict)
        self.assertEqual(self.ok('evm-status', 'rent', self.port), conflict)
        self.assertEqual(self.submit(signed.stdout).stdout, conflict)
        self.assertIn(b'Stale nonce', self.refused(*cmd[:3], 'again', hex(2 * tip), hex(2 * cap), hex(2 * cap * 21000)))

    def test_native_cancellation(self):
        self.start('eth', 'sepolia', 11155111)
        self.cancellation(self.ok(*self.prepare()))
        self.assertEqual(int(self.rpc('eth_getBalance', TO, 'latest'), 16), 0)

    def test_token_cancellation(self):
        self.cancellation(self.token_plan())
        self.assertEqual(int(self.rpc('eth_getStorageAt', TO, '0x0', 'latest'), 16), 0)

    def test_token_storage_gas(self):
        self.start('eth', 'sepolia', 11155111)
        # The transfer writes five new slots. A 100,000-gas simulation must fail.
        code = '60016001556001600255600160035560016004556001600555'
        self.rpc('anvil_setCode', TO, '0x60003560e01c63a9059cbb14601957600160005260206000f35b'
                 + code + '600160005260206000f3')
        self.rpc('anvil_setBalance', ETH, hex(CAP * 300000))
        self.rpc('evm_mine')
        self.sync()
        self.ok('evm-token', 'alice', self.port, 'coin', TO, '-')
        args = ('evm-token-prepare', 'alice', self.port, 'rent', 'coin', ETH, '0x1', hex(TIP), hex(CAP))
        self.assertIn(b'Gas budget exceeded', self.refused(*args, hex(CAP * 100000)))
        unsigned = self.ok(*args, hex(CAP * 300000))
        signed = invoke(['eth', 'sign', '--network', 'sepolia'], unsigned)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        sent = self.submit(signed.stdout)
        self.assertEqual(sent.returncode, 0, sent.stderr)
        self.rpc('evm_mine')
        receipt = self.rpc('eth_getTransactionReceipt', sent.stdout.decode().split()[0])
        self.assertEqual(receipt['status'], '0x1')
        self.assertGreater(int(receipt['gasUsed'], 16), 100000)
        saved = check_payment_time(self.args, 'rent', 'evm-status', 'rent', self.port)
        self.assertEqual(saved['outcome'], 'confirmed')

    def test_token_payment(self):
        self.start('eth', 'sepolia', 11155111)
        recipient = '0x' + '34' * 20
        track = ('evm-token', 'alice', self.port, 'coin', TO, '6')
        plan = ('evm-token-prepare', 'alice', self.port, 'rent', 'coin', recipient,
                hex(VALUE), hex(TIP), hex(CAP), hex(CAP * 100000))

        def install(scale=6, transfer=TRANSFER):
            self.rpc('anvil_setCode', TO, token_code(scale, transfer))
            self.rpc('evm_mine')

        self.rpc('anvil_setStorageAt', TO, '0x' + ETH[2:].zfill(64), '0x' + f'{VALUE+5:064x}')
        # Revert, false, non-boolean, then one encoded in 31 or 33 bytes.
        for bad in ('60006000fd', '600060005260206000f3', '600260005260206000f3',
                    '6001600052601f6001f3', '600160015260216000f3'):
            install(transfer=bad)
            self.sync()
            self.ok(*track)
            self.refused(*plan)
        install()
        self.sync()
        self.refused(*plan)
        self.ok(*track)
        self.refused(*plan[:-1], hex(CAP * 100000 - 1))
        self.refused(*plan[:6], hex(VALUE + 6), *plan[7:])
        self.refused(*plan[:6], '0x0', *plan[7:])
        self.rpc('anvil_setBalance', ETH, hex(CAP * 100000 - 1))
        self.rpc('evm_mine')
        self.sync()
        self.ok(*track)
        self.refused(*plan)
        self.rpc('anvil_setBalance', ETH, hex(CAP * 100000))
        self.rpc('anvil_setStorageAt', TO, '0x' + ETH[2:].zfill(64), '0x' + f'{VALUE:064x}')
        self.rpc('evm_mine')
        self.sync()
        self.ok(*track)
        unsigned = self.ok(*plan)
        self.refused(*self.prepare(plan='native'))
        args = ['eth', 'sign', '--network', 'sepolia']
        wrong = invoke([*args, '--path', PATH[:-1] + '1'], unsigned)
        self.assertEqual(wrong.returncode, 0, wrong.stderr)
        self.assertNotEqual(self.submit(wrong.stdout).returncode, 0)
        signed = invoke(args, unsigned)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        install(scale=7)
        self.assertNotEqual(self.submit(signed.stdout).returncode, 0)
        self.assertEqual(self.rpc('eth_getTransactionCount', ETH, 'pending'), '0x0')
        install()
        self.check_payment(signed.stdout, 100000, recipient, True)
        for owner, units in ((ETH, 0), (recipient, VALUE)):
            data = '0x70a08231' + owner[2:].zfill(64)
            self.assertEqual(int(self.rpc('eth_call', {'to': TO, 'data': data}, 'latest'), 16), units)
        self.assertIn(b'base units: 0 ', self.ok(*track))

    def test_preview_token_behavior(self):
        self.start('eth', 'sepolia', 11155111)
        recipient = '0x' + '34' * 20
        code = token_code(transfer='')
        success = '600160005260206000f3'
        # Emit Transfer(sender, recipient, value) without updating storage.
        log = '602435600052600435337f' + keccak(text='Transfer(address,address,uint256)').hex() + '60206000a3'
        self.rpc('anvil_setStorageAt', TO, '0x' + ETH[2:].zfill(64), '0x' + f'{VALUE:064x}')
        self.rpc('anvil_setCode', TO, code + log + success)
        self.rpc('evm_mine')
        self.sync()
        self.ok('evm-token', 'alice', self.port, 'coin', TO, '6')
        unsigned = self.ok('evm-token-prepare', 'alice', self.port, 'rent', 'coin', recipient,
                           hex(VALUE), hex(TIP), hex(CAP), hex(CAP * 100000))
        self.assertEqual([row['delta'] for row in self.preview(gas=100000)], ['0', '0', '0'])
        for value, status in ((0, 'failed'), (2, 'unavailable')):
            self.rpc('anvil_setCode', TO, code + f'60{value:02x}60005260206000f3')
            self.rpc('evm_mine')
            self.assertEqual(self.report('rent', self.port)['status'], status)
        # Debit the whole amount, but retain one unit.
        transfer = '602435335403335560016024350360043555'
        self.rpc('anvil_setCode', TO, code + transfer + success)
        self.rpc('evm_mine')
        before = self.balances(recipient, True)
        preview = self.preview(gas=100000)
        self.assertEqual(preview[-1]['delta'], str(VALUE - 1))
        signed = invoke(['eth', 'sign', '--network', 'sepolia'], unsigned)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        sent = self.submit(signed.stdout)
        self.assertEqual(sent.returncode, 0, sent.stderr)
        self.rpc('evm_mine')
        receipt = self.rpc('eth_getTransactionReceipt', sent.stdout.decode().split()[0])
        self.compare(preview, receipt, before, recipient, True)

    def allowances(self, name='alice'):
        before = Path(self.args[1]).read_bytes()
        args = ('evm-allowances', name)
        result = view(*self.args, *args)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual(self.ok(*args), result.stdout)
        self.assertEqual(Path(self.args[1]).read_bytes(), before)
        data = json.loads(result.stdout)['result']
        self.assertIs(data['complete'], False)
        self.assertIn('Only spenders', data['reason'])
        return data['allowances']

    def approval_token(self, behavior='write'):
        # allowance(owner, spender) reads storage[keccak(owner || spender)].
        read = '6040600460003760406000205460005260206000f3'
        write = '60243533600052600435602052604060002055'
        yes = '600160005260206000f3'
        approve = {'write': write + yes, 'noop': yes, 'false': '600060005260206000f3', 'empty': '00'}[behavior]
        jump = 0x35 + 15 + len(read) // 2
        self.rpc('anvil_setCode', TO, token_code(transfer=f'60003560e01c63095ea7b31460{jump:02x}57{read}5b{approve}'))
        self.rpc('evm_mine')
        self.sync()
        self.ok('evm-token', 'alice', self.port, 'usd', TO, '6')

    def approve(self, plan, units, contract=TO, spender='0x' + 'ab' * 20):
        return ('evm-approve', 'alice', self.port, plan, 'usd', contract, spender,
                str(units), hex(TIP), hex(CAP), hex(100000 * CAP))

    def approval_result(self, plan):
        result = json.loads(view(*self.args, 'outcome', plan).stdout)['result']
        rows = json.loads(view(*self.args, 'payments', 'alice').stdout)['result']['rows']
        self.assertIn(result, rows)
        return result

    def sign_change(self, plan, units, chain='eth', net='sepolia'):
        obj = json.loads(self.ok(*self.approve(plan, units)))['result']
        saved = self.plan(plan)
        self.assertEqual(obj, {'plan': plan, 'payload': saved['payload']})
        payload = obj['payload']
        self.assertTrue(payload.startswith('approve:0x02'))
        fields = rlp.decode(bytes.fromhex(payload[12:]))
        spender = self.approve(plan, units)[6]
        self.assertEqual(fields[5:8], [bytes.fromhex(TO[2:]), b'', keccak(text='approve(address,uint256)')[:4]
                                      + encode(['address', 'uint256'], [spender, units])])
        review = json.loads(view(*self.args, 'review', plan).stdout)['result']
        self.assertEqual(review['allowance']['spender'], spender)
        self.assertEqual(review['allowance']['target'], str(units))
        self.assertEqual(review['allowance']['asset']['id'], TO)
        for key, field in zip(('nonce', 'priority', 'price', 'gas'), fields[1:5]):
            self.assertEqual(review['allowance'][key], str(int.from_bytes(field, 'big')))
        self.assertEqual(review['outputs'], [])
        signed = invoke([chain, 'sign', '--network', net], payload.encode())
        self.assertEqual(signed.returncode, 0, signed.stderr)
        checked = subprocess.run([BINARY.with_name('sigmoid-wallet'), *self.args, 'validate-return', '1', plan,
                                  saved['identity'], 'alice', net], input=signed.stdout, capture_output=True, timeout=20)
        self.assertEqual(checked.returncode, 0, checked)
        self.assertFalse(json.loads(checked.stdout)['result']['submitted'])
        return signed.stdout

    def confirm_change(self, plan, signed, target, expected):
        sent = self.submit(signed, plan=plan)
        self.assertEqual(sent.returncode, 0, sent.stderr)
        txid = '0x' + keccak(bytes.fromhex(signed.decode().strip()[2:])).hex()
        self.assertIn(txid.encode(), sent.stdout)
        self.assertIsNone(self.approval_result(plan)['allowance']['status'])
        self.mine_change(plan, txid, target, expected)

    def mine_change(self, plan, txid, target, expected):
        self.rpc('evm_mine')
        receipt = self.rpc('eth_getTransactionReceipt', txid)
        self.assertEqual(receipt['status'], '0x1')
        status = self.ok('evm-status', plan, self.port)
        verdict = 'set' if expected == target else 'different'
        self.assertIn(b'confirmed at', status)
        self.assertIn(f'allowance {verdict}: requested {target}, observed {expected}'.encode(), status)
        result = self.approval_result(plan)
        self.assertEqual(result['outcome'], 'confirmed')
        self.assertEqual(result['allowance']['status'], verdict)
        self.assertEqual(result['allowance']['observed'], str(expected))
        self.assertEqual(result['allowance']['block'], receipt['blockHash'])
        self.assertEqual(self.live_allowance(), expected)
        self.assertEqual(self.allowances()[0]['amount'], str(expected))

    def live_allowance(self):
        data = keccak(text='allowance(address,address)')[:4] + encode(['address', 'address'], [ETH, self.approve('grant', 0)[6]])
        return int(self.rpc('eth_call', {'to': TO, 'data': '0x' + data.hex()}, 'latest'), 16)

    def pending_change(self, plan, units):
        signed = self.sign_change(plan, units)
        sent = self.submit(signed, plan=plan)
        self.assertIn(b' submitted', sent.stdout, sent.stderr)
        self.assertEqual(self.approval_result(plan)['actions'], ['speed_up', 'cancel'])
        return signed

    def bump_change(self, plan, name, multiplier):
        tip, price = multiplier * TIP, multiplier * CAP
        payload = self.ok('evm-speed-up', plan, self.port, name, hex(tip), hex(price), hex(price * 100000))
        fields = rlp.decode(bytes.fromhex(self.plan(plan)['payload'][12:]))
        fields[2:4] = [tip, price]
        self.assertEqual(payload.strip(), b'approve:0x02' + rlp.encode(fields).hex().encode())
        self.assertEqual(self.approval_result(name)['allowance'], self.approval_result(plan)['allowance'])
        self.refused('evm-preview', name, self.port)
        signed = invoke(['eth', 'sign', '--network', 'sepolia'], payload)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        sent = self.submit(signed.stdout, plan=name)
        self.assertIn(b' submitted', sent.stdout, sent.stderr)
        return sent.stdout.split()[0].decode()

    def test_approval_speed_up(self):
        self.start('eth', 'sepolia', 11155111)
        self.approval_token()
        self.pending_change('grant', VALUE)
        cmd = ('evm-speed-up', 'grant', self.port, 'fast')
        self.assertIn(b'10%', self.refused(*cmd, hex(TIP * 11 // 10 - 1), hex(2 * CAP), hex(200000 * CAP)))
        self.assertIn(b'budget', self.refused(*cmd, hex(2 * TIP), hex(2 * CAP), hex(200000 * CAP - 1)))
        self.bump_change('grant', 'fast', 2)
        self.assertIn(b'10%', self.refused(*cmd[:3], 'again', hex(2 * TIP), hex(2 * CAP), hex(200000 * CAP)))
        txid = self.bump_change('grant', 'again', 3)
        self.mine_change('again', txid, VALUE, VALUE)
        self.assertIn(b'plan again; allowance set', self.ok('evm-status', 'grant', self.port))
        for name in ('grant', 'fast'):
            result = self.approval_result(name)
            self.assertIsNone(result['allowance']['status'])
            self.assertEqual(result['actions'], [])
        for action in ('evm-cancel', 'evm-speed-up'):
            self.assertIn(b'Stale nonce', self.refused(action, 'grant', self.port, 'late', hex(TIP*4), hex(CAP*4), hex(CAP*400000)))
        self.approval_token()
        self.pending_change('revoke', 0)
        txid = self.bump_change('revoke', 'urgent', 2)
        self.mine_change('urgent', txid, 0, 0)

    def test_approval_original_wins(self):
        self.start('eth', 'sepolia', 11155111)
        self.approval_token()
        signed = self.pending_change('grant', VALUE)
        self.bump_change('grant', 'fast', 2)
        self.rpc('anvil_dropAllTransactions')
        txid = self.rpc('eth_sendRawTransaction', signed.decode().strip())
        self.mine_change('grant', txid, VALUE, VALUE)
        self.assertIn(b'plan grant; allowance set', self.ok('evm-status', 'fast', self.port))
        self.assertIsNone(self.approval_result('fast')['allowance']['status'])

    def test_approval_cancellation(self):
        self.start('eth', 'sepolia', 11155111)
        self.approval_token()
        self.pending_change('grant', VALUE)
        self.assertEqual(self.live_allowance(), 0)
        payload = self.ok('evm-cancel', 'grant', self.port, 'stop', hex(2 * TIP), hex(2 * CAP), hex(CAP * 42000))
        self.assertEqual(payload.strip(), b'0x02' + rlp.encode([11155111, 0, 2 * TIP, 2 * CAP, 21000,
                                                              bytes.fromhex(ETH[2:]), 0, b'', []]).hex().encode())
        signed = invoke(['eth', 'sign', '--network', 'sepolia'], payload)
        sent = self.submit(signed.stdout, plan='stop')
        self.assertIn(b' submitted', sent.stdout, sent.stderr)
        self.rpc('evm_mine')
        status = self.ok('evm-status', 'grant', self.port)
        self.assertIn(b'confirmed at', status)
        self.assertIn(b'plan stop', status)
        self.assertNotIn(b'allowance', status)
        self.assertNotIn('allowance', self.approval_result('stop'))
        self.assertIsNone(self.approval_result('grant')['allowance']['status'])
        self.assertEqual(self.live_allowance(), 0)

    def test_approval_changes(self):
        self.start('eth', 'sepolia', 11155111)
        for behavior in ('false', 'empty'):
            self.approval_token(behavior)
            self.assertIn(b'did not return true', self.refused(*self.approve('grant', VALUE)))
        self.approval_token()
        for units in (0, 2**256 - 1, 2**256, '01', '-1'):
            self.refused(*self.approve('grant', units))
        self.refused(*self.approve('grant', VALUE, spender='0x' + '00' * 20))
        self.refused(*self.approve('grant', VALUE, contract=ETH))
        self.rpc('evm_mine')
        self.assertIn(b'Stale', self.refused(*self.approve('grant', VALUE)))
        self.approval_token()
        signed = self.sign_change('grant', VALUE)
        self.assertIn(b'reserved', self.refused(*self.approve('other', 1)))
        self.refused('evm-preview', 'grant', self.port)
        bump = ('evm-speed-up', 'grant', self.port, 'new', hex(TIP*2), hex(CAP*2), hex(CAP*200000))
        slot = '0x' + keccak(encode(['address', 'address'], [ETH, self.approve('grant', VALUE)[6]])).hex()
        self.rpc('anvil_setStorageAt', TO, slot, f'0x{VALUE-1:064x}')
        self.rpc('evm_mine')
        self.assertIn(b'allowance changed', self.refused(*bump))
        self.rpc('anvil_setStorageAt', TO, slot, f'0x{0:064x}')
        altered = signed.replace(f'{VALUE:064x}'.encode(), f'{VALUE+1:064x}'.encode())
        self.assertNotEqual(self.submit(altered, plan='grant').returncode, 0)
        self.approval_token('false')
        self.assertIn(b'did not return true', self.refused(*bump))
        self.assertIn(b'did not return true', self.submit(signed, plan='grant').stderr)
        self.approval_token()
        self.confirm_change('grant', signed, VALUE, VALUE)
        self.approval_token()
        self.assertIn(b'Revoke', self.refused(*self.approve('next', 1)))
        self.assertIn(b'already', self.refused(*self.approve('next', VALUE)))
        revoke = self.sign_change('revoke', 0)
        self.rpc('anvil_setStorageAt', TO, slot, f'0x{VALUE-1:064x}')
        self.rpc('evm_mine')
        self.assertIn(b'allowance changed', self.submit(revoke, plan='revoke').stderr)
        self.assertIn(b'allowance changed', self.refused(bump[0], 'revoke', *bump[2:]))
        self.rpc('anvil_setStorageAt', TO, slot, f'0x{VALUE:064x}')
        self.rpc('evm_mine')
        self.confirm_change('revoke', revoke, 0, 0)
        self.approval_token()
        target = 2**256 - 2
        replacement = self.sign_change('next', target)
        snapshot = self.rpc('evm_snapshot')
        self.confirm_change('next', replacement, target, target)

        def replaced(method, *params):
            result = self.rpc(method, *params)
            if method == 'eth_getTransactionReceipt':
                result['blockHash'] = '0x' + 'ff' * 32
            return {'result': result}

        with proxy(replaced) as port:
            self.assertIn(b'not canonical', self.refused('evm-status', 'next', port))
        self.assertIsNone(self.approval_result('next')['allowance']['status'])
        self.assertIn(b'allowance set', self.ok('evm-status', 'next', self.port))
        self.assertTrue(self.rpc('evm_revert', snapshot))
        self.rpc('anvil_dropAllTransactions')
        self.rpc('evm_mine')
        self.assertNotIn(b'allowance set', self.ok('evm-status', 'next', self.port))
        self.assertIsNone(self.approval_result('next')['allowance']['status'])

    def test_approval_evidence(self):
        self.start('eth', 'sepolia', 11155111)
        self.approval_token()
        self.confirm_change('grant', self.sign_change('grant', 5), 5, 5)
        height = self.rpc('eth_blockNumber')
        self.rpc('evm_mine')
        head = self.rpc('eth_blockNumber')
        saved = self.allowances()

        for changed in ('head', 'receipt', 'behind'):
            observed = False

            def inconsistent(method, *params):
                nonlocal observed
                result = self.rpc(method, *params)
                if method == 'eth_call':
                    observed = True
                    result = f'0x{9:064x}'
                elif changed == 'behind' and method == 'eth_blockNumber':
                    result = hex(int(height, 16) - 1)
                elif observed and method == 'eth_getBlockByNumber' and (
                    (changed == 'head' and params[0] == head)
                    or (changed == 'receipt' and params[0] == height)
                ):
                    result['hash'] = '0x' + 'ff' * 32
                return {'result': result}

            with self.subTest(changed=changed), proxy(inconsistent) as port:
                self.assertIn(b'not canonical', self.refused('evm-status', 'grant', port))
                self.assertTrue(observed)
                self.assertIsNone(self.approval_result('grant')['allowance']['status'])
                self.assertEqual(self.allowances(), saved)

        def failed(method, *params):
            result = self.rpc(method, *params)
            if method == 'eth_getTransactionReceipt':
                result['status'] = '0x0'
            return {'result': result}

        with proxy(failed) as port:
            self.assertIn(b'allowance failed', self.ok('evm-status', 'grant', port))
        result = self.approval_result('grant')['allowance']
        self.assertEqual((result['status'], result['observed']), ('failed', '5'))

    def test_approval_noop(self):
        self.start('eth', 'sepolia', 11155111)
        self.approval_token('noop')
        self.confirm_change('noop', self.sign_change('noop', 5), 5, 0)

        def missing(method, *params):
            return {'result': '0x' if method == 'eth_call' else self.rpc(method, *params)}

        with proxy(missing) as port:
            self.assertIn(b'could not verify', self.ok('evm-status', 'noop', port))
        result = self.approval_result('noop')
        self.assertEqual(result['outcome'], 'confirmed')
        self.assertEqual(result['allowance']['status'], 'unknown')
        self.assertIsNone(result['allowance']['observed'])

    def test_hyper_approval(self):
        self.start('hype', 'testnet', 998)
        self.approval_token()
        self.confirm_change('hyper', self.sign_change('hyper', 7, 'hype', 'testnet'), 7, 7)

    def test_allowances(self):
        self.start('eth', 'sepolia', 11155111)
        other = '0x' + '34' * 20
        spenders = ['0x' + byte * 20 for byte in ('56', '78', 'ab')]
        maximum = 2**256 - 1
        # Return storage[keccak256(calldata)], so either wrong argument changes the answer.
        for token in (TO, other):
            self.rpc('anvil_setCode', token, '0x366000600037366000205460005260206000f3')
        selector = keccak(text='allowance(address,address)')[:4]
        calls = [selector + encode(['address', 'address'], [ETH, s]) for s in spenders]
        for data, amount in zip(calls, (0, VALUE, maximum)):
            self.rpc('anvil_setStorageAt', TO, '0x' + keccak(data).hex(), f'0x{amount:064x}')
        self.rpc('evm_mine')
        self.sync()
        tip = self.rpc('eth_getBlockByNumber', 'latest', False)['hash']
        pin = {'blockHash': tip, 'requireCanonical': True}
        self.ok('evm-token', 'alice', self.port, 'usd', TO, '-')
        self.ok('evm-token', 'alice', self.port, 'second', other, '-')
        query = ('evm-allowance', 'alice', self.port)
        self.refused(*query, 'missing', TO, spenders[0])
        self.refused(*query, 'usd', other, spenders[0])
        for bad in ('', '0x' + '00' * 20, '0x' + '00' * 19, '0x' + 'zz' * 20, '0x' + '11' * 21):
            self.refused(*query, 'usd', TO, bad)
        self.assertEqual(self.allowances(), [])
        for spender, data, expected in zip(spenders, calls, (0, VALUE, maximum)):
            independent = self.rpc('eth_call', {'to': TO, 'data': '0x' + data.hex()}, pin)
            self.assertEqual(int(independent, 16), expected)
            start = int(time.time())
            self.ok(*query, 'usd', TO, spender)
            row = self.allowances()[-1]
            self.assertEqual(row['amount'], str(expected))
            self.assertIs(row['unlimited'], expected == maximum)
            self.assertEqual(row['owner'], ETH.lower())
            self.assertEqual(row['spender'], spender)
            self.assertEqual(row['contract'], TO)
            self.assertEqual(row['domain'], 'eth:sepolia')
            self.assertEqual(row['genesis'], self.root)
            self.assertEqual(row['observation'], {'hash': tip, 'lower_bound': False})
            self.assertIs(row['stale'], False)
            self.assertTrue(start <= int(row['refreshed_at']) <= int(time.time()))
        self.ok('create', 'bob', 'eth', '--network', 'sepolia', ETH, '--path', PATH)
        self.ok('evm-sync', 'bob', self.port, self.root, '5')
        self.ok('evm-token', 'bob', self.port, 'usd', other, '-')
        self.ok('evm-allowance', 'bob', self.port, 'usd', other, spenders[-1])
        bob, = self.allowances('bob')
        self.assertEqual((bob['contract'], bob['amount']), (other, '0'))
        original = self.allowances()
        for wrong in ('0x', '0x' + '00'*31, '0x' + '00'*33, '0x' + 'g'*64, '0X' + '0'*64, '0x' + '0'*63,
                      'eth_chainId', 'genesis'):
            def reply(method, *params):
                if method == 'eth_call':
                    return dict(result='0x' + '0'*64 if wrong in ('eth_chainId', 'genesis') else wrong)
                if method == wrong:
                    return dict(result='0x1')
                if wrong == 'genesis' and method == 'eth_getBlockByNumber' and params[0] == '0x0':
                    return dict(result={'hash': tip})
                return dict(result=self.rpc(method, *params))

            with proxy(reply) as port:
                self.refused('evm-allowance', 'alice', port, 'usd', TO, spenders[-1])
            self.assertEqual(self.allowances(), original)
        self.rpc('evm_mine')
        self.sync()
        stale = self.allowances()
        self.assertEqual(stale, [dict(row, stale=True) for row in original])
        seen = []

        def record(method, *params):
            if method == 'eth_call':
                seen.append(params)
                return dict(result='0x' + 'AF'*32)
            return dict(result=self.rpc(method, *params))

        with proxy(record) as port:
            self.ok('evm-allowance', 'alice', port, 'usd', TO, spenders[-1].replace('ab', 'AB'))
        new_tip = self.rpc('eth_getBlockByNumber', 'latest', False)['hash']
        self.assertEqual(seen, [({'to': TO, 'data': '0x' + calls[-1].hex()}, dict(pin, blockHash=new_tip))])
        self.assertEqual(json.loads(view(*self.args, 'evm-allowance', 'alice').stdout)['error']['code'], 'unsupported')
        refreshed = self.allowances()
        self.assertEqual(refreshed[:-1], stale[:-1])
        self.assertIs(refreshed[-1]['stale'], False)
        self.assertEqual(refreshed[-1]['amount'], str(int('af'*32, 16)))
        self.assertEqual(self.allowances('bob'), [bob])

    def test_hyper_allowance(self):
        self.start('hype', 'testnet', 998)
        anchor = self.rpc('eth_getBlockByNumber', 'latest', False)['hash']
        self.rpc('anvil_setCode', TO, '0x600160005260206000f3')
        self.rpc('evm_mine')
        self.ok('evm-token', 'alice', self.port, 'usd', TO, '-')
        self.ok('evm-allowance', 'alice', self.port, 'usd', TO, ETH)
        row, = self.allowances()
        self.assertEqual(row['observation'], {'hash': anchor, 'lower_bound': True})
        self.assertEqual(row['amount'], '1')

    def test_token_balances(self):
        self.start('eth', 'sepolia', 11155111)
        other = '0x' + '34' * 20

        def install(addr, decimals, units):
            def word(value):
                return '7f' + f'{value:064x}' + '60005260206000f3'

            scale = '60006000fd' if decimals is None else word(decimals)
            code = '60003560e01c8063313ce567146042576395d89b411460' + f'{67+len(scale)//2:02x}' + '57'
            code += word(units) + '5b' + scale + '5b' + word(int.from_bytes(b'USD'.ljust(32, b'\0'), 'big'))
            self.rpc('anvil_setCode', addr, '0x' + code)
            self.rpc('evm_mine')

        install(TO, 0, 2**256 - 1)
        install(other, 255, 0)
        for token in (TO, other):
            symbol = self.rpc('eth_call', {'to': token, 'data': '0x95d89b41'}, 'latest')
            self.assertEqual(bytes.fromhex(symbol[2:]).rstrip(b'\0'), b'USD')
        track = ('evm-token', 'alice', self.port)
        first = self.ok(*track, 'usd', TO, '0')
        self.assertIn(f'eth:sepolia {TO} decimals: 0 base units: {2**256-1} '.encode(), first)
        self.refused(*track, 'usd', other, '0')
        self.sync()
        self.refused('evm-allowance', 'alice', self.port, 'usd', other, ETH)
        self.refused(*track, 'second', other, '256')
        self.assertIn(b'decimals: 255 base units: 0 ', self.ok(*track, 'second', other, '255'))
        install(TO, 1, 17)
        self.refused(*track, 'usd', TO, '0')
        self.assertEqual(self.ok('evm-token-show', 'alice', 'usd'), first)
        for target in ('0x313ce567', '0x70a08231'):
            def short(method, *params):
                if method == 'eth_call':
                    size = 31 if params[0]['data'].startswith(target) else 32
                    return dict(result='0x' + '00' * size)
                return dict(result=self.rpc(method, *params))

            with proxy(short) as port:
                self.assertIn(b'Expected one ABI word', self.refused('evm-token', 'alice', port, 'usd', TO, '0'))
            self.assertEqual(self.ok('evm-token-show', 'alice', 'usd'), first)
        unknown = '0x' + '56' * 20
        install(unknown, None, 17)
        self.refused(*track, 'unknown', unknown, '0')
        self.assertIn(b'decimals: - base units: 17 ', self.ok(*track, 'unknown', unknown, '-'))
        self.ok('create', 'bob', 'eth', '--network', 'mainnet', ETH, '--path', PATH)
        self.refused('evm-token-show', 'bob', 'usd')
        self.refused('evm-token', 'bob', self.port, 'usd', TO, '1')

    def base(self, balance=VALUE * 2, sepolia=False):
        self.launch(['anvil', '--optimism', '--host', '127.0.0.1', '--port', '0', '--accounts', '0',
                     '--chain-id', '84532' if sepolia else '8453', '--no-mining'], 'Listening on 127.0.0.1:')
        self.root = ('0x0dcc9e089e30b90ddfc55be9a37dd15bc551aeee999d2e2b51414c54eaf934e4' if sepolia else
                     '0xf712aa9241cc24369b143cf6dce85f0902a9731e70d66818a3a5845b296c73dd')
        self.oracle = '0x420000000000000000000000000000000000000f'
        self.rpc('anvil_setBalance', ETH, hex(balance))
        self.ok('create', 'alice', 'base', '--network', 'sepolia' if sepolia else 'mainnet', ETH, '--path', PATH)
        self.calls = []
        self.fault = None
        self.posts = []
        self.drop = None
        self.receipt_fields = {}
        self.tx_fields = {}
        self.timestamp = None
        self.wrong_chain = False
        self.wrong_genesis = False
        self.estimate = None

        def reply(method, *args):
            if method == 'eth_estimateGas' and self.estimate is not None:
                return dict(result=hex(self.estimate))
            if method == 'eth_getBlockByNumber' and args[0] == '0x0':
                return dict(result={'hash': '0x' + '11' * 32 if self.wrong_genesis else self.root})
            if method == 'eth_chainId' and self.wrong_chain:
                return dict(result='0x1')
            if method == 'eth_sendRawTransaction':
                self.posts.append(args[0])
                if self.drop == 'before':
                    return None
                result = self.rpc(method, *args)
                return None if self.drop == 'after' else dict(result=result)
            if method in ('eth_getTransactionReceipt', 'eth_getTransactionByHash'):
                result = self.rpc(method, *args)
                if result:
                    fields = self.receipt_fields if method == 'eth_getTransactionReceipt' else self.tx_fields
                    for key, value in fields.items():
                        if value is None:
                            result.pop(key, None)
                        else:
                            result[key] = value
                return dict(result=result)
            if method == 'eth_getBlockByNumber' and self.timestamp is not None:
                return dict(result={**self.rpc(method, *args), 'timestamp': hex(self.timestamp)})
            if method == 'eth_call' and args[0]['to'].lower() == self.oracle:
                data = args[0]['data']
                self.calls.append((data, args[1]))
                if data.startswith('0xf1c7a58b') and self.fault is not None:
                    return dict(result=self.fault)
                if data.startswith('0x275aedd2') and self.move:
                    self.rpc('evm_mine')
            if method == 'eth_simulateV1':
                return dict(error=dict(code=-32601, message='unsupported'))
            return dict(result=self.rpc(method, *args))

        self.move = False
        self.local = self.port
        self.port = self.enterContext(proxy(reply))
        self.rpc('anvil_mine', '0x5')
        self.sync()

    def install_oracle(self, data=21_888_000_081, operator=0, version='1.6.0'):
        # Tiny selector-dispatch contract returning ABI words from recorded fee vectors.
        responses = {'54fd4d50': encode(['string'], [version]), '960e3a23': 1, 'b54501bc': 1,
                     '105d0b81': 1, 'f1c7a58b': data, '275aedd2': operator}
        code = ''
        for selector, value in responses.items():
            raw = value if isinstance(value, bytes) else value.to_bytes(32, 'big')
            body = ''.join(f'7f{raw[i:i+32].hex()}60{i:02x}52' for i in range(0, len(raw), 32))
            body += f'60{len(raw):02x}6000f3'
            branch = f'60003560e01c63{selector}1415'
            end = len(code + branch + body) // 2 + 4
            code += branch + f'61{end:04x}57' + body + '5b'
        self.rpc('anvil_setCode', self.oracle, '0x' + code + '60006000fd')
        self.rpc('evm_mine')
        self.sync()

    def base_quote(self, plan, output, gas, operator, data=21_888_000_081):
        tip = self.rpc('eth_getBlockByNumber', 'latest', False)['hash']
        expected = dict(block=tip, executionMaxWei=str(gas * CAP), dataEstimateWei=str(data),
                        operatorEstimateWei=str(operator), totalEstimateWei=str(gas * CAP + data + operator),
                        balanceMarginWei=str(data + operator))
        saved = self.plan(plan)
        size = len(bytes.fromhex(saved['payload'].split('0x')[1]))
        # Base network-fees worked examples: FastLZ upper size 200 or the 100-byte floor.
        signed = size + 68
        fastlz = signed + signed // 255 + 16
        scaled = max(100_000_000, 836_500 * fastlz - 42_585_600)
        self.assertEqual(data, scaled * (1368 * 10**10 * 16 + 810949) // 10**12)
        tag = dict(blockHash=tip, requireCanonical=True)
        self.assertIn((f'0xf1c7a58b{size:064x}', tag), self.calls)
        if operator:
            self.assertIn((f'0x275aedd2{gas:064x}', tag), self.calls)
        self.assertEqual(output, expected)
        review = json.loads(view(*self.args, 'review', plan).stdout)['result']
        self.assertEqual(review['fee'], dict(kind='execution_maximum', amount=str(gas * CAP), cap=str(gas * CAP)))
        self.assertEqual(review['baseFeeEstimate'], expected)
        self.assertEqual(self.report(plan, self.port)['fee'], expected)

    def test_base_fees(self):
        # Base network-fees worked example, floor case, plus Jovian scalar=3, constant=7.
        data = 21_888_000_081
        operator = 21000 * 3 * 100 + 7
        self.base(VALUE + CAP * 21000 + 2 * (data + operator))
        self.assertIn(b'cannot enforce a hard total fee cap',
                      self.refused(*self.prepare(), '--total-fee-cap', hex(CAP * 21000)))
        self.assertIn(b'oracle', self.refused(*self.prepare()))
        self.install_oracle(version='1.7.0')
        self.assertIn(b'oracle', self.refused(*self.prepare()))
        self.install_oracle(operator=operator)
        for self.fault in ('0x', '0x' + '00' * 31, '0x' + '00' * 33, '0x' + 'GG' * 32):
            self.assertIn(b'32-byte', self.refused(*self.prepare()))
        self.fault = '0x' + 'ff' * 32
        self.assertIn(b'Insufficient', self.refused(*self.prepare()))
        self.fault = None
        self.move = True
        self.assertIn(b'Stale', self.refused(*self.prepare()))
        self.move = False
        self.assertIn(b'Stale', self.refused(*self.prepare()))
        self.sync()
        self.assertIn(b'Insufficient', self.refused(*self.prepare(value=VALUE + 1)))
        self.assertIn(b'budget', self.refused(*self.prepare(budget=CAP * 21000 - 1)))
        output = self.ok(*self.prepare()).splitlines()
        self.base_quote('rent', json.loads(output[-1]), 21000, operator)
        self.assertIn('unsigned', self.status())
        signed = self.sign_item('rent', 'base', 'mainnet')
        self.fault = f'0x{data + 1:064x}'
        self.assertIn(b'Insufficient balance', self.submit(signed).stderr)
        self.assertEqual(self.posts, [])
        self.fault = None
        self.assertIn(b'submitted', self.submit(signed).stdout)
        self.rpc('evm_mine')
        self.sync()
        self.assertNotEqual(view(*self.args, 'review', 'rent').returncode, 0)
        self.assertIsNone(json.loads(view(*self.args, 'preview', 'rent').stdout)['result']['report'])
        self.assertIn(b'Stale', self.refused('evm-preview', 'rent', self.port))

    def test_base_max_operator(self):
        gas, scalar, constant = 2**24, 2**32 - 1, 2**64 - 1
        self.base(balance=VALUE + gas * CAP + 10**18)
        self.install_oracle()
        self.estimate = gas
        self.ok(*self.prepare(budget=gas * CAP))
        signed = self.sign_item('rent', 'base', 'mainnet')
        self.assertIn(b'submitted', self.submit(signed).stdout)
        self.rpc('evm_mine')
        self.receipt_fields = dict(gasUsed=hex(gas), effectiveGasPrice='0x1', l1Fee='0x0',
                                   operatorFeeScalar=hex(scalar), operatorFeeConstant=hex(constant))
        for self.timestamp, variable in [(1746806401, gas * scalar // 10**6), (1764691201, gas * scalar * 100)]:
            self.assertIn(f'Total fee: {gas + variable + constant} wei.', self.status())
        self.receipt_fields['gasUsed'] = hex(gas + 1)
        self.assertIn('Fee unknown', self.status())

    def test_base_lifecycle(self):
        self.base()
        self.install_oracle()
        self.ok(*self.prepare())
        signed = self.sign_item('rent', 'base', 'mainnet')
        raw = signed.strip().decode()
        txid = '0x' + keccak(hexstr=raw).hex()
        self.wrong_chain = True
        self.assertIn(b'chain ID', self.submit(signed).stderr)
        self.wrong_chain = False
        self.wrong_genesis = True
        self.assertIn(b'genesis', self.submit(signed).stderr)
        self.wrong_genesis = False
        self.assertEqual(self.posts, [])
        self.install_oracle(data=50_000_000_000, operator=3)
        before = self.balances(TO)
        snap = self.rpc('evm_snapshot')
        for self.drop, state in [('before', 'missing'), ('after', 'pending')]:
            self.assertNotEqual(self.submit(signed).returncode, 0)
            self.assertIsNone(self.plan('rent')['submitted'])
            self.assertEqual(self.status(), f'{txid} {state}')
        self.drop = None
        self.assertIn(b'pending', self.submit(signed).stdout)
        self.assertEqual(self.posts, [raw, raw])
        self.rpc('evm_mine')
        receipt = self.rpc('eth_getTransactionReceipt', txid)
        self.assertEqual(receipt['from'].lower(), ETH.lower())
        gas = int(receipt['gasUsed'], 16)
        execution = gas * int(receipt['effectiveGasPrice'], 16)
        self.assertEqual(self.balances(TO), [before[0] - VALUE - execution, before[1] + VALUE])
        for field in ('transactionHash', 'from', 'to', 'blockHash'):
            self.receipt_fields = {field: '0x' + '55' * (20 if field in ('from', 'to') else 32)}
            self.refused('evm-status', 'rent', self.port)
            self.assertFalse(self.plan('rent')['confirmed'])
        self.receipt_fields = {}
        for field, bad in [('hash', '0x' + '56' * 32), ('nonce', '0x1'), ('to', ETH), ('value', '0x0'),
                           ('from', TO), ('chainId', '0x1'), ('input', '0x01')]:
            self.tx_fields = {field: bad}
            self.refused('evm-status', 'rent', self.port)
            self.assertFalse(self.plan('rent')['confirmed'])
        self.tx_fields = {}
        # OP Anvil lacks the full op-geth receipt. Vary the fee fields without changing inclusion.
        evidence = dict(l1Fee='0x0', operatorFeeScalar='0x0', operatorFeeConstant='0x0')
        self.receipt_fields = evidence
        self.assertIn(f'Total fee: {execution} wei. Not final.', self.status())
        self.receipt_fields = dict(l1Fee='0x3', operatorFeeScalar=hex(2**32 - 1), operatorFeeConstant=hex(2**64 - 1))
        self.assertIn(f'Total fee: {execution + 3 + gas * (2**32 - 1) * 100 + 2**64 - 1} wei.', self.status())
        for key, bad in [('l1Fee', None), ('l1Fee', '0x'), ('l1Fee', '0x00'), ('l1Fee', '0xg'),
                         ('l1Fee', 12), ('l1Fee', hex(2**256)), ('gasUsed', None),
                         ('effectiveGasPrice', '0x01'), ('operatorFeeScalar', None),
                         ('operatorFeeConstant', None), ('operatorFeeScalar', hex(2**32)),
                         ('operatorFeeConstant', hex(2**64))]:
            self.receipt_fields = {**evidence, key: bad}
            self.assertIn('Fee unknown', self.status(), (key, bad))
            result = self.approval_result('rent')
            self.assertEqual(result['outcome'], 'confirmed')
            self.assertIn('Fee unknown', result['detail'])
        self.receipt_fields = dict(l1Fee='0x' + 'F' * 64, operatorFeeScalar='0x35', operatorFeeConstant='0x7')
        for self.timestamp, operator in [(1746806400, 0), (1746806401, gas * 53 // 10**6 + 7),
                                         (1764691201, gas * 53 * 100 + 7)]:
            total = execution + 2**256 - 1 + operator
            self.assertIn(f'Total fee: {total} wei.', self.status())
            self.assertIn(str(total), self.approval_result('rent')['detail'])
        self.timestamp = None
        self.receipt_fields = {}
        history = self.sync()
        self.assertIn(txid.encode(), history)
        original = self.args
        self.args = ('--db', original[1] + '.restored')
        self.ok('create', 'alice', 'base', '--network', 'mainnet', ETH, '--path', PATH)
        self.assertEqual(self.sync(), history)
        self.args = original
        self.assertTrue(self.rpc('evm_revert', snap))
        self.rpc('anvil_dropAllTransactions')
        self.assertEqual(self.status(), f'{txid} missing')
        self.assertNotIn('Total fee', self.approval_result('rent')['detail'])
        self.assertNotIn(txid.encode(), self.sync())

    def test_base_revert(self):
        self.base()
        self.install_oracle()
        self.ok(*self.prepare())
        sent = self.submit(self.sign_item('rent', 'base', 'mainnet'))
        self.assertEqual(sent.returncode, 0, sent.stderr)
        before = self.balances(TO)
        self.rpc('anvil_setCode', TO, '0x60006000fd')
        self.rpc('evm_mine')
        receipt = self.rpc('eth_getTransactionReceipt', sent.stdout.split()[0].decode())
        fee = int(receipt['gasUsed'], 16) * int(receipt['effectiveGasPrice'], 16)
        self.assertEqual(self.balances(TO), [before[0] - fee, before[1]])
        self.receipt_fields = dict(l1Fee='0x0', operatorFeeScalar='0x0', operatorFeeConstant='0x0')
        status = self.status()
        self.assertIn(' failed at ', status)
        self.assertIn(f'Total fee: {fee} wei.', status)

    def test_base_replacements(self):
        self.base()
        self.install_oracle()
        self.ok(*self.prepare())
        # An empty block makes the previous balance snapshot too old for a new review.
        self.rpc('evm_mine')
        self.assertIn(b'Sync', self.refused('evm-speed-up', 'rent', self.port, 'rush',
                                           hex(2 * TIP), hex(2 * CAP), hex(2 * CAP * 21000)))
        self.sync()
        self.assertIn(b'submitted', self.submit(self.sign_item('rent', 'base', 'mainnet')).stdout)
        for command, plan, multiple in [('evm-speed-up', 'rush', 2), ('evm-cancel', 'stop', 3)]:
            args = command, 'rent', self.port, plan, hex(TIP * multiple), hex(CAP * multiple), hex(CAP * multiple * 21000)
            self.fault = '0x' + 'ff' * 32
            self.assertIn(b'Insufficient', self.refused(*args))
            self.fault = f'0x{multiple:064x}'
            estimate = json.loads(self.ok(*args).splitlines()[-1])
            self.assertEqual(estimate['dataEstimateWei'], str(multiple))
            self.assertEqual(estimate['executionMaxWei'], str(CAP * multiple * 21000))
            self.assertEqual(json.loads(view(*self.args, 'review', plan).stdout)['result']['baseFeeEstimate'], estimate)
            signed = self.sign_item(plan, 'base', 'mainnet')
            self.fault = '0x' + 'ff' * 32
            self.assertIn(b'Insufficient', self.submit(signed, plan=plan).stderr)
            self.fault = None
            self.assertIn(b'submitted', self.submit(signed, plan=plan).stdout)
        self.rpc('evm_mine')
        self.assertIn('plan stop', self.status())
        self.assertEqual(self.balances(TO)[1], 0)
        self.assertTrue(self.plan('stop')['confirmed'])
        self.assertFalse(self.plan('rent')['confirmed'])

    def test_base_batch(self):
        required = 3 * 10**18 + 42000 * CAP + 4 * 21_888_000_081
        self.base(required - 1)
        self.install_oracle(version='1.3.0')
        rows = [(TO, '1', 'rent'), ('0x' + '34' * 20, '2', 'food')]
        self.assertIn(b'Insufficient', self.refused(*self.batch(rows, 42000 * CAP)))
        self.rpc('anvil_setBalance', ETH, hex(required))
        self.rpc('evm_mine')
        self.sync()
        output = self.ok(*self.batch(rows, 42000 * CAP))
        totals = json.loads(output.splitlines()[-1])
        self.assertEqual(totals['totalEstimateWei'], str(42000 * CAP + 2 * 21_888_000_081))
        self.assertEqual(totals['operatorEstimateWei'], '0')
        self.assertFalse(any(data.startswith('0x275aedd2') for data, _ in self.calls))
        for plan in ('pay-1', 'pay-2'):
            self.assertIn(b'submitted', self.submit(self.sign_item(plan, 'base', 'mainnet'), plan=plan).stdout)
        self.rpc('evm_mine')
        for plan in ('pay-1', 'pay-2'):
            self.assertIn(b'confirmed', self.ok('evm-status', plan, self.port))
        report = json.loads(view(*self.args, 'reconcile', 'pay').stdout)
        self.assertEqual(report, json.loads(self.ok('reconcile', 'pay')))
        self.assertEqual(report['result']['confirmed'], str(3 * 10**18))
        self.assertEqual(report['result']['executionMaxWei'], str(42000 * CAP))
        self.assertEqual([int(self.rpc('eth_getBalance', row[0], 'latest'), 16) for row in rows], [10**18, 2 * 10**18])

    def test_base_transfer(self):
        self.base(sepolia=True)
        self.install_oracle(data=27_297_487_973)
        self.rpc('anvil_setCode', TO, token_code())
        self.rpc('anvil_setStorageAt', TO, '0x' + ETH[2:].zfill(64), '0x' + f'{VALUE:064x}')
        self.rpc('evm_mine')
        self.sync()
        self.ok('evm-token', 'alice', self.port, 'coin', TO, '6')
        output = self.ok('evm-token-prepare', 'alice', self.port, 'rent', 'coin', '0x' + '34' * 20,
                         '0x1', hex(TIP), hex(CAP), hex(100000 * CAP))
        self.base_quote('rent', json.loads(output.splitlines()[-1]), 100000, 0, 27_297_487_973)
        recipient = '0x' + '34' * 20
        signed = self.sign_item('rent', 'base', 'sepolia')
        plan = self.plan('rent')
        for action, args in [('validate-return', []), ('submit-plan', [self.port])]:
            result = subprocess.run([BINARY.with_name('sigmoid-wallet'), *self.args, action, '1', 'rent',
                                     plan['identity'], 'alice', 'sepolia', *args],
                                    input=signed, capture_output=True, timeout=20)
            self.assertEqual(result.returncode, 0, result)
            self.assertEqual(json.loads(result.stdout)['result']['submitted'], bool(args))
        self.rpc('evm_mine')
        self.assertIn(' confirmed at ', self.status())
        self.assertEqual(self.balances(recipient, True)[1:], [VALUE - 1, 1])

    def test_base_allowance(self):
        self.base(sepolia=True)
        self.install_oracle(data=27_297_487_973, operator=17, version='1.4.0')
        self.approval_token()
        result = json.loads(self.ok(*self.approve('grant', 42)))['result']
        self.base_quote('grant', result['baseFeeEstimate'], 100000, 17, 27_297_487_973)
        self.confirm_change('grant', self.sign_item('grant', 'base', 'sepolia'), 42, 42)
        self.sync()
        self.ok('evm-token', 'alice', self.port, 'usd', TO, '6')
        self.ok(*self.approve('revoke', 0))
        signed = self.sign_item('revoke', 'base', 'sepolia')
        self.assertIn(b'submitted', self.submit(signed, plan='revoke').stdout)
        faster = self.ok('evm-speed-up', 'revoke', self.port, 'fast', hex(2 * TIP), hex(2 * CAP), hex(200000 * CAP))
        self.assertEqual(json.loads(faster.splitlines()[-1])['operatorEstimateWei'], '17')
        self.confirm_change('fast', self.sign_item('fast', 'base', 'sepolia'), 0, 0)
        self.assertEqual(self.approval_result('revoke')['outcome'], 'replaced')

    def mcp_payment(self, token=False, revert=False):
        request = dict(kind='evm', to=TO, amount=str(VALUE), priority=str(TIP),
                       max_fee_per_gas=str(CAP), gas_budget=str(CAP * 21000))
        prepare = self.prepare()
        if token:
            request.update(kind='erc20', asset='coin', to='0x' + '34' * 20, gas_budget=str(CAP * 100000))
            prepare = ('evm-token-prepare', 'alice', self.port, 'rent', 'coin', request['to'],
                       hex(VALUE), hex(TIP), hex(CAP), hex(CAP * 100000))
            self.rpc('anvil_setStorageAt', TO, '0x' + ETH[2:].zfill(64), '0x' + f'{VALUE+5:064x}')
            for code in (('60006000fd', TRANSFER) if revert else (TRANSFER,)):
                self.rpc('anvil_setCode', TO, token_code(6, code))
                self.rpc('evm_mine')
                self.sync()
                self.ok('evm-token', 'alice', self.port, 'coin', TO, '6')
                if code != TRANSFER:
                    self.refused(*prepare)
                    error = agent(self.args[1], 'alice', self.port, refused=True, **request)
                    self.assertEqual(error['code'], 'simulation_refused')
                    agent(self.args[1], 'alice', self.port, refused=True, request='revert', **request)
        db = Path(self.args[1])
        copy = db.with_name('cli.db')
        copy.write_bytes(db.read_bytes())
        preview = agent(db, 'alice', self.port, **request)
        payload = prepared(db, 'alice', self.port, request, preview)
        expected = wallet('--db', str(copy), *prepare)
        self.assertEqual(expected.returncode, 0, expected.stderr)
        self.assertEqual(self.ok(*prepare), expected.stdout)
        self.assertEqual(self.plan('rent')['payload'], payload)
        report = wallet('--db', str(copy), 'evm-preview', 'rent', self.port)
        self.assertEqual(report.returncode, 0, report.stderr)
        compare_preview(preview, ('--db', str(copy)), 'rent', json.loads(report.stdout))
        self.assertEqual(agent(db, 'alice', self.port, plan='rent'), preview)
        self.assertNotIn(expected.stdout.decode().strip(), str(preview))
        return preview

    def test_mcp_ethereum(self):
        self.start('eth', 'sepolia', 11155111)
        request = dict(kind='evm', to=TO, amount=str(VALUE + 1), priority=str(TIP),
                       max_fee_per_gas=str(CAP), gas_budget=str(CAP * 21000))
        self.refused(*self.prepare(value=VALUE + 1))
        error = agent(self.args[1], 'alice', self.port, refused=True, **request)
        self.assertEqual(error['code'], 'insufficient_funds')
        failed = agent(self.args[1], 'alice', self.port, refused=True, request='failed', **request)
        self.assertEqual(failed['code'], 'insufficient_funds')
        self.mcp_payment()
        original = self.args
        self.args = ['--db', str(Path(original[1]).with_name('agent.db'))]
        request.update(profile='alice', request='A' * 64, amount=str(VALUE))
        result, = offline(self.args[1], 'alice', request)
        plan = result['result']['plan']
        agent(self.args[1], port=self.port, refused=True, **dict(request, request='duplicate_nonce'))
        manual = str(Path(original[1]).with_name('manual.db'))
        with sqlite3.connect(manual) as conn, sqlite3.connect(original[1]) as source:
            source.backup(conn)
            conn.execute('DELETE FROM evm_plans')
        created = wallet('--db', manual, *self.prepare(plan=plan))
        self.assertEqual(created.returncode, 0, created.stderr)
        before = Path(manual).read_bytes()
        conflict, = offline(manual, 'alice', request)
        self.assertEqual(conflict['error']['code'], 'preparation_refused')
        self.assertEqual(Path(manual).read_bytes(), before)
        signed = self.sign_item(plan)
        self.assertEqual(self.submit(signed, plan=plan).returncode, 0)
        for mine in (False, True):
            if mine:
                self.rpc('evm_mine')
                self.ok('evm-status', plan, self.port)
            replay, = offline(self.args[1], 'alice', request)
            self.assertEqual(replay['result']['plan'], plan)
            self.assertEqual(replay['result']['state'], self.plan(plan)['state'])
            self.assertTrue(replay['result']['submitted'])
            self.assertEqual(replay['result']['confirmed'], mine)

    def test_mcp_erc20(self):
        self.start('eth', 'sepolia', 11155111)
        self.mcp_payment(token=True, revert=True)

    def test_mcp_hyper_token(self):
        self.start('hype', 'testnet', 998)
        self.mcp_payment(token=True)

    def test_mcp_base_token(self):
        self.base(sepolia=True)
        self.install_oracle()
        self.mcp_payment(token=True)
        self.assertFalse(self.posts)

    def test_mcp_hyperevm(self):
        self.start('hype', 'testnet', 998)
        self.mcp_payment()

    def test_mcp_base(self):
        self.base()
        self.install_oracle()
        self.wrong_genesis = True
        error = agent(self.args[1], 'alice', self.port, refused=True, kind='evm', to=TO,
                      amount=str(VALUE), priority=str(TIP), max_fee_per_gas=str(CAP), gas_budget=str(CAP * 21000))
        self.assertEqual(error['code'], 'wrong_network')
        self.wrong_genesis = False
        preview = self.mcp_payment()
        self.assertEqual(preview['review']['fee']['kind'], 'execution_maximum')
        self.assertEqual(preview['simulation']['fee']['dataEstimateWei'], '21888000081')
        self.assertFalse(self.posts)

    def test_ethereum(self):
        self.lifecycle('eth', 'sepolia', 11155111)

    def test_hyperevm(self):
        self.lifecycle('hype', 'testnet', 998)

    def test_ethereum_mainnet_id(self):
        self.lifecycle('eth', 'mainnet', 1)

    def test_hyperevm_mainnet_id(self):
        self.lifecycle('hype', 'mainnet', 999)

    def test_family_reorg(self):
        signed = self.payment('eth', 'sepolia', 11155111)
        self.rpc('anvil_setBalance', ETH, hex(VALUE + CAP * 42000))
        self.rpc('evm_mine')
        unsigned = self.ok('evm-speed-up', 'rent', self.port, 'fast', hex(2 * TIP), hex(2 * CAP), hex(CAP * 42000))
        fast = invoke(['eth', 'sign', '--network', 'sepolia'], unsigned).stdout
        snapshot = self.rpc('evm_snapshot')
        original = self.submit(signed).stdout.split()[0]
        self.assertEqual(self.ok('evm-status', 'fast', self.port), b'fast unsigned; pending ' + original + b'\n')
        self.rpc('evm_mine')
        first = self.submit(fast, plan='fast').stdout
        self.assertIn(original + b' confirmed at ', first)
        self.assertIn(b'plan rent', first)
        self.assertTrue(self.plan('rent')['confirmed'])
        self.assertFalse(self.plan('fast')['confirmed'])

        def hide(method, *params):
            if method in ('eth_getTransactionReceipt', 'eth_getTransactionByHash'):
                return {'result': None}
            return {'result': self.rpc(method, *params)}

        with proxy(hide) as port:
            for name, data in [('fast', fast), ('rent', signed)]:
                self.assertIn(b'nonce conflict: nonce consumed; winner unknown', self.submit(data, port, name).stdout)
        self.assertEqual(self.ok('evm-status', 'fast', self.port), first)
        self.assertTrue(self.rpc('evm_revert', snapshot))
        self.rpc('anvil_dropAllTransactions')
        self.assertIn(b' missing', self.ok('evm-status', 'fast', self.port))
        self.assertFalse(self.plan('rent')['confirmed'])
        snapshot = self.rpc('evm_snapshot')
        sent = self.submit(fast, plan='fast')
        self.assertIn(b' submitted', sent.stdout, sent.stderr)
        self.rpc('evm_mine')
        second = self.submit(signed).stdout
        self.assertIn(sent.stdout.split()[0] + b' confirmed at ', second)
        self.assertIn(b'plan fast', second)
        self.assertTrue(self.plan('fast')['confirmed'])
        self.assertFalse(self.plan('rent')['confirmed'])

        self.assertTrue(self.rpc('evm_revert', snapshot))
        self.rpc('anvil_dropAllTransactions')
        signer = Account.from_mnemonic(PHRASE, account_path=PATH)
        foreign = signer.sign_transaction(dict(type=2, chainId=11155111, nonce=0, gas=21000, to=TO,
            value=1, maxFeePerGas=CAP, maxPriorityFeePerGas=TIP))
        self.rpc('eth_sendRawTransaction', '0x' + foreign.raw_transaction.hex())
        self.rpc('evm_mine')
        for name, data in [('fast', fast), ('rent', signed)]:
            response = self.submit(data, plan=name)
            self.assertIn(b'nonce conflict: nonce consumed; winner unknown', response.stdout, response.stderr)
            self.assertFalse(self.plan(name)['confirmed'])

    def test_conflict(self):
        signed = self.payment('eth', 'sepolia', 11155111)
        self.rpc('anvil_setNonce', ETH, '0x1')
        self.assertIn(b'nonce conflict: nonce consumed; winner unknown', self.submit(signed).stdout)
        self.assertEqual(self.rpc('eth_getBlockByNumber', 'pending', False)['transactions'], [])

    def test_reverted_execution(self):
        signed = self.payment('eth', 'sepolia', 11155111)
        result = self.submit(signed)
        self.assertTrue(result.stdout.endswith(b' submitted\n'), result.stderr)
        self.rpc('anvil_setCode', TO, '0x60006000fd')
        self.rpc('evm_mine')
        self.assertIn(' failed at 1 ', self.status())
        self.assertNotIn(result.stdout.split()[0], self.sync())

    def test_refusals(self):
        self.start('eth', 'sepolia', 11155111)
        self.rpc('anvil_setChainId', 1)
        self.refused(*self.prepare())
        self.rpc('anvil_setChainId', 11155111)
        self.rpc('anvil_setCode', TO, '0x6000')
        self.rpc('evm_mine')
        self.refused(*self.prepare())
        self.sync()
        self.refused(*self.prepare())
        self.rpc('anvil_setCode', TO, '0x')
        self.rpc('evm_mine')
        self.sync()
        self.rpc('anvil_setNonce', ETH, '0x1')
        self.refused(*self.prepare())
