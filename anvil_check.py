from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler, HTTPServer
from threading import Thread
from eth_utils import keccak
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from eth_account import Account
import rlp

from check import BINARY, PHRASE, check_substitution, invoke
from test_profiles import ETH, PATH
from test_wallet import wallet

TO = '0x' + '12' * 20
CAP = 30_000_000_000
TIP = 2_000_000_000
VALUE = 2**80 + 17


class Anvil(unittest.TestCase):
    def start(self, chain, net, identity):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.args = ('--db', str(Path(tmp.name) / 'wallet.db'))
        node = subprocess.Popen(['anvil', '--host', '127.0.0.1', '--port', '0', '--accounts', '0',
                                 '--chain-id', str(identity), '--no-mining'], cwd=tmp.name,
                                stdout=subprocess.PIPE, text=True)
        self.addCleanup(node.stdout.close)
        self.addCleanup(node.wait, 5)
        self.addCleanup(node.terminate)
        for line in node.stdout:
            if 'Listening on 127.0.0.1:' in line:
                self.port = line.strip().rsplit(':', 1)[1]
                break
        else:
            self.fail('Anvil did not start')
        self.rpc('anvil_setBalance', ETH, hex(VALUE + CAP * 21000))
        self.root = self.rpc('eth_getBlockByNumber', '0x0', False)['hash']
        self.ok('create', 'alice', chain, '--network', net, ETH, '--path', PATH)
        self.sync()

    def rpc(self, method, *args):
        conn = HTTPConnection('127.0.0.1', int(self.port), timeout=5)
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

    def payment(self, chain, net, identity):
        self.start(chain, net, identity)
        self.refused(*self.prepare(budget=CAP * 21000 - 1))
        self.refused(*self.prepare(value=VALUE + 1))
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

    def submit(self, data, port=None):
        return subprocess.run([BINARY.with_name('sigmoid-wallet'), *self.args, 'evm-submit', 'rent', port or self.port],
                              input=data, capture_output=True, timeout=20)

    def status(self):
        return self.ok('evm-status', 'rent', self.port).decode().strip()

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
        rpc = self.rpc

        class Drop(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_POST(self):
                data = json.loads(self.rfile.read(int(self.headers['Content-Length'])))
                method = data['method']
                result = rpc(method, *data['params'])
                if method == 'eth_sendRawTransaction':
                    calls.append(result)
                    return
                body = json.dumps(dict(jsonrpc='2.0', id=data['id'], result=result)).encode()
                self.send_response(200)
                self.send_header('Content-Length', str(len(body)))
                self.end_headers()
                self.wfile.write(body)

        with HTTPServer(('127.0.0.1', 0), Drop) as server:
            Thread(target=server.serve_forever, args=(0.02,), daemon=True).start()
            try:
                port = str(server.server_port)
                lost = self.submit(signed, port)
                self.assertNotEqual(lost.returncode, 0, lost)
                self.assertEqual(self.status(), txid + ' pending')
                retry = self.submit(signed, port)
                self.assertEqual(retry.stdout.decode().strip(), txid + ' pending', retry.stderr)
                self.assertEqual(calls, [txid])
            finally:
                server.shutdown()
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

    def test_ethereum(self):
        self.lifecycle('eth', 'sepolia', 11155111)

    def test_hyperevm(self):
        self.lifecycle('hype', 'testnet', 998)

    def test_ethereum_mainnet_id(self):
        self.lifecycle('eth', 'mainnet', 1)

    def test_hyperevm_mainnet_id(self):
        self.lifecycle('hype', 'mainnet', 999)

    def test_conflict(self):
        signed = self.payment('eth', 'sepolia', 11155111)
        self.rpc('anvil_setNonce', ETH, '0x1')
        self.assertTrue(self.submit(signed).stdout.endswith(b' nonce conflict\n'))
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
