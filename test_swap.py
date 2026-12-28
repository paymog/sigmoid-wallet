import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch

from eth_account import Account
import rlp

from check import command
from test_eth import ETH_MAINNET
from test_profiles import ETH
from uniswap import A, B, ROUTER, call

REVIEW = ['eth', 'review', '--network', 'mainnet']
FIELDS = '(address,address,uint24,address,uint256,uint256,uint256,uint160)'
AMOUNT = 2**200 + 42
MINIMUM = 2**256 - 1
ROUTER02 = '0x68b3465833fb72a70ecdf485e0e4c7bd8665fc45'


def swap(a=A, b=B, tier=3000, recipient=ETH, deadline=2**32 - 1, amount=AMOUNT, minimum=MINIMUM, limit=0):
    return call(f'exactInputSingle({FIELDS})', [FIELDS], (a, b, tier, recipient, deadline, amount, minimum, limit))


def packet(data=None, to=ROUTER, nonce=128, tip=2, cap=3, gas=200000, value=0, access=(), chain=1, kind='swap'):
    fields = [chain, nonce, tip, cap, gas, bytes.fromhex(to[2:]), value, bytes.fromhex((data or swap())[2:]), access]
    return f'{kind}:0x02'.encode() + rlp.encode(fields).hex().encode()


class Swap(unittest.TestCase):
    def refused(self, result, why):
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(result.stdout, b'')
        self.assertIn(why, result.stderr)

    def ok(self, result):
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip().decode()

    def test_review_sign(self):
        self.assertIn(b'swap:0x', subprocess.check_output(['./sigmoid', 'eth', '--help']))
        request = packet()
        review = command(REVIEW, request)
        code = self.ok(review)
        self.assertEqual(code, hashlib.sha256(f'sigmoid-review-v1\nETH:1:swap\n{ETH}\n'.encode() + request).hexdigest())
        for line in ['Action: Uniswap v3 exact-input swap', 'Network: Ethereum Mainnet chain ID: 1',
                     f'Router: {ROUTER}', f'Token sent: {A}', f'Exact input (base units): {AMOUNT}',
                     f'Token received: {B}', f'Minimum output (base units): {MINIMUM}',
                     'Pool fee (per million): 3000', f'Recipient: your account {ETH.lower()}',
                     'Deadline (Unix seconds): 4294967295', 'Deadline: 2106-02-07 06:28:15 UTC',
                     'Nonce: 128', 'Gas limit: 200000', 'Max priority fee (wei/gas): 2',
                     'Max fee (wei/gas): 3', 'Total fee bound: 600000 wei',
                     'does not know these tokens or whether the price is fair', 'Check the deadline']:
            self.assertIn(line.encode(), review.stderr)
        self.refused(command([*ETH_MAINNET, '--approve', '0' * 64], request), b'Approval mismatch')
        args = [*ETH_MAINNET, '--approve', code]
        approval = call('approve(address,uint256)', ['address', 'uint256'], ROUTER, AMOUNT)
        grant = packet(approval, A, kind='approve')
        grant_code = self.ok(command(REVIEW, grant))
        self.refused(command([*ETH_MAINNET, '--approve', grant_code], request), b'Approval mismatch')
        self.refused(command(args, grant), b'Approval mismatch')
        signed = command(args, request)
        raw = bytes.fromhex(self.ok(signed)[2:])
        self.assertEqual(review.stderr, signed.stderr)
        self.assertEqual(Account.recover_transaction(raw), ETH)
        self.assertEqual(rlp.decode(raw[1:])[:9], rlp.decode(bytes.fromhex(request[9:].decode())))
        for changed in [packet(swap(B, A)), packet(swap(tier=500)), packet(swap(deadline=1)),
                        packet(swap(amount=1)), packet(swap(minimum=1)), packet(nonce=0), packet(gas=200001),
                        packet(cap=4), packet(tip=1), request[:7] + request[7:].upper()]:
            self.refused(command(args, changed), b'Approval mismatch')
        for tier, stamp in [(100, 0), (500, 951782400), (3000, 2**31), (10000, 4107542400)]:
            result = command(REVIEW, packet(swap(tier=tier, deadline=stamp), nonce=0, tip=0))
            self.ok(result)
            self.assertIn(time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime(stamp)).encode(), result.stderr)

    def test_mutations(self):
        data = packet()
        baseline = command(REVIEW, data)
        self.ok(baseline)
        raw = bytearray.fromhex(data[7:].decode())
        for i in range(len(raw)):
            with self.subTest(offset=i):
                raw[i] ^= 1
                changed = command(REVIEW, b'swap:0x' + raw.hex().encode())
                raw[i] ^= 1
                if changed.returncode == 0:
                    self.assertNotEqual(changed.stderr, baseline.stderr)
                else:
                    self.refused(changed, b'exactInputSingle')

    def test_reject(self):
        code = self.ok(command(REVIEW, packet()))
        multi = call('multicall(bytes[])', ['bytes[]'], [bytes.fromhex(swap()[2:])])
        path = bytes.fromhex(A[2:] + '000bb8' + B[2:])
        params = '(bytes,address,uint256,uint256,uint256)'
        exact = call(f'exactInput({params})', [params], (path, ETH, 123, 10, 1))
        zero = '0x' + '00' * 20
        bad = [multi, exact, swap(a=zero), swap(b=zero), swap(a=B), swap(tier=250), swap(recipient=zero),
               swap(recipient=A), swap(deadline=2**32), swap(amount=0), swap(minimum=0), swap(limit=1),
               swap()[:-2], swap() + '00']
        for offset in [4, 36, 68, 100]:
            pos = 2 + offset * 2
            bad.append(swap()[:pos] + '01' + swap()[pos + 2:])
        for data in [*(packet(v) for v in bad), packet(to=ROUTER02), packet(to=B), packet(value=1),
                     packet(access=[[bytes(20), []]]), packet(chain=2), packet(nonce=2**64 - 1),
                     packet(tip=4), packet(cap=2**255), packet(gas=20999), packet(nonce=b'\0\x80'), packet() + b'00']:
            for args in [REVIEW, [*ETH_MAINNET, '--approve', code]]:
                self.refused(command(args, data), b'swap')
        for chain, net in [('base', 'mainnet'), ('eth', 'sepolia'), ('hype', 'mainnet')]:
            self.refused(command([chain, 'review', '--network', net], packet()), b'Ethereum mainnet')

    def test_budget(self):
        asset = 'evm:1:erc20:' + A[2:]
        rules = (f'version 1\nnetwork evm:1\nsigner {ETH}\nfee 600000\ncurrency -\nfiat-payment -\nfiat-fee -\napprover -\n'
                 f'asset {asset}\naction transfer\nrecipients {ROUTER}\npayment {AMOUNT}\ndaily {2 * AMOUNT}\nsecond -\n'
                 'asset evm:1:native\naction transfer\nrecipients any\npayment 0\ndaily 6000000\nsecond -\n')
        with tempfile.TemporaryDirectory() as home, patch.dict(os.environ, SIGMOID_HOME=home):
            path = Path(home) / 'rules'
            path.write_text(rules.replace(ROUTER, B))
            self.ok(command(['policy', 'enroll', str(path)]))
            self.refused(command(REVIEW, packet()), b'recipient not allowed')
            path.write_text(rules)
            self.ok(command(['policy', 'enroll', str(path), '--replace']))
            self.refused(command(REVIEW, packet(swap(B, A))), b'unknown asset')
            self.refused(command(REVIEW, packet(swap(amount=AMOUNT + 1, minimum=1))), b'payment exceeds cap')
            self.refused(command(REVIEW, packet(cap=4)), b'fee exceeds cap')
            approval = call('approve(address,uint256)', ['address', 'uint256'], ROUTER, AMOUNT)
            next_code = self.ok(command(REVIEW, packet(nonce=129)))
            for data in [packet(approval, A, nonce=127, kind='approve'), packet()]:
                code = self.ok(command(REVIEW, data))
                self.ok(command([*ETH_MAINNET, '--approve', code], data))
            usage = self.ok(command(['policy', 'usage', ETH]))
            self.assertEqual(next(int(l.split()[2]) for l in usage.splitlines() if l.startswith(asset + ' ')), 2 * AMOUNT)
            self.refused(command(REVIEW, packet(nonce=129)), b'daily limit exceeded')
            self.refused(command([*ETH_MAINNET, '--approve', next_code], packet(nonce=129)), b'daily limit exceeded')
