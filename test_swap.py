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
import vault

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


class Signer(unittest.TestCase):
    def refused(self, result, why):
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(result.stdout, b'')
        self.assertIn(why, result.stderr)

    def ok(self, result):
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip().decode()


class Swap(Signer):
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


PINS = ['--vault', B, '--asset', A]


def request(data, to=B, **kwargs):
    return packet(data, to=to, kind='vault', **kwargs)


class Vault(Signer):
    def test_vault_sign(self):
        for chain, net, identity in [('eth', 'mainnet', 1), ('eth', 'sepolia', 11155111),
                                     ('base', 'mainnet', 8453), ('base', 'sepolia', 84532),
                                     ('hype', 'mainnet', 999), ('hype', 'testnet', 998)]:
            help_text = subprocess.check_output(['./sigmoid', chain, '--help'])
            self.assertIn(b'--vault ADDRESS --asset ADDRESS', help_text)
            self.assertIn(b'vault:0x', help_text)
            args = ['--network', net, *PINS]
            previous = '0' * 64
            for data, label, units in [(vault.deposit(ETH, MINIMUM), 'Deposit assets', 'assets'),
                                       (vault.redeem(ETH, MINIMUM), 'Redeem vault shares', 'vault shares')]:
                raw = request(data, chain=identity)
                review = command([chain, 'review', *args], raw)
                code = self.ok(review)
                for line in [f'Action: {label}', f'Network: {chain}:{net}', f'Vault: {B}', f'Asset named by you: {A}',
                             f'Exact input (base units): {MINIMUM}', f'Input: {units}', f'Receiver: your account {ETH.lower()}',
                             f'Owner: your account {ETH.lower()}', 'Nonce: 128', 'Gas limit: 200000',
                             'Max priority fee (wei/gas): 2', 'Max fee (wei/gas): 3', 'fee bound: 600000 wei',
                             'There is no minimum', 'vault decides how much you receive', 'preview is not part of what you sign',
                             'does not know this vault', 'cannot check the asset']:
                    self.assertIn(line.encode(), review.stderr)
                self.assertNotIn(b'output', review.stderr.lower())
                sign = [chain, 'sign', *args, '--approve']
                self.refused(command([*sign, previous], raw), b'Approval mismatch')
                signed = command([*sign, code], raw)
                self.assertEqual(review.stderr, signed.stderr)
                tx = bytes.fromhex(self.ok(signed)[2:])
                self.assertEqual(Account.recover_transaction(tx), ETH)
                self.assertEqual(rlp.decode(tx[1:])[:9], rlp.decode(bytes.fromhex(raw[10:].decode())))
                previous = code

    def test_length_boundary(self):
        for nonce, prefix in [(0, '02f8ff'), (128, '02f90100')]:
            raw = request(vault.redeem(ETH, 1), nonce=nonce, gas=21000, tip=2**216, cap=2**216)
            code = self.ok(command([*REVIEW, *PINS], raw))
            signed = self.ok(command([*ETH_MAINNET, *PINS, '--approve', code], raw))
            self.assertTrue(signed.startswith('0x' + prefix), signed)
            self.assertEqual(Account.recover_transaction(signed), ETH)

    def test_mutations(self):
        for data in [vault.deposit(ETH, 1), vault.redeem(ETH, 1)]:
            raw = request(data)
            baseline = command([*REVIEW, *PINS], raw)
            code = self.ok(baseline)
            self.assertEqual(code, hashlib.sha256(f'sigmoid-review-v1\nETH:1:vault:{A[2:]}\n{ETH}\n'.encode() + raw).hexdigest())
            self.refused(command([*ETH_MAINNET, '--vault', B, '--asset', ROUTER, '--approve', code], raw), b'Approval mismatch')
            for field, text in enumerate([raw[8:].decode(), B[2:], A[2:]]):
                value = bytearray.fromhex(text)
                for i in range(len(value)):
                    with self.subTest(field=field, offset=i):
                        value[i] ^= 1
                        changed = [raw, B, A]
                        changed[field] = '0x' + value.hex() if field else b'vault:0x' + value.hex().encode()
                        value[i] ^= 1
                        result = command([*REVIEW, '--vault', changed[1], '--asset', changed[2]], changed[0])
                        if result.returncode:
                            self.refused(result, b'vault')
                        else:
                            self.assertNotEqual(result.stderr, baseline.stderr)
                            self.assertNotEqual(result.stdout, baseline.stdout)

    def test_reject(self):
        deposit = vault.deposit(ETH, 10)
        redeem = vault.redeem(ETH, 10)
        raw = request(deposit)
        args = [*REVIEW, *PINS]
        code = self.ok(command(args, raw))
        self.assertEqual(self.ok(command([*args, '--path', "m/44'/60'/0'/0/0"], raw)), code)
        self.refused(command(REVIEW, raw), b'--vault ADDRESS --asset ADDRESS')
        for partial in [PINS[:2], PINS[2:]]:
            self.refused(command([*REVIEW, *partial], raw), b'Expected')
        for other in [packet(), packet(kind='approve'), packet(kind='erc20'), raw[6:], b'{}']:
            self.refused(command(args, other), b'require a vault:0x request')
        zero = '0x' + '00' * 20
        for v, a in [(B, B), (ETH, A), (B, ETH), (B, zero), (zero, A), (B, A[:-2]), (B[:-2], A)]:
            self.refused(command([*REVIEW, '--vault', v, '--asset', a], request(deposit, to=v)), b'address')
        bad = [call('mint(uint256,address)', ['uint256', 'address'], 10, ETH),
               call('withdraw(uint256,address,address)', ['uint256', 'address', 'address'], 10, ETH, ETH),
               call('multicall(bytes[])', ['bytes[]'], [bytes.fromhex(deposit[2:])]),
               vault.deposit(A, 10), vault.deposit(ETH, 0), vault.redeem(ETH, 0),
               call('redeem(uint256,address,address)', ['uint256', 'address', 'address'], 10, A, ETH),
               call('redeem(uint256,address,address)', ['uint256', 'address', 'address'], 10, ETH, A),
               deposit[:74] + '01' + deposit[76:], redeem[:138] + '01' + redeem[140:], deposit + '00', redeem[:-2]]
        for invalid in [*(request(data) for data in bad), request(deposit, value=1), request(deposit, to=A),
                        request(deposit, access=[[bytes(20), []]]), request(deposit, chain=998),
                        request(deposit, nonce=b'\x00\x80'), request(deposit, cap=2**255), request(redeem, gas=20999),
                        request(redeem, tip=4), request(redeem, nonce=2**64-1), raw + b'00', raw + b' minimum 5']:
            for mode in [args, [*ETH_MAINNET, *PINS, '--approve', code]]:
                self.refused(command(mode, invalid), b'hexadecimal' if invalid.endswith(b' minimum 5') else b'vault')

    def test_budget(self):
        header = (f'version 1\nnetwork evm:1\nsigner {ETH}\nfee 600000\ncurrency -\nfiat-payment -\nfiat-fee -\napprover -\n')
        native = 'asset evm:1:native\naction transfer\nrecipients any\npayment 0\ndaily 6000000\nsecond -\n'

        def token(address, cap, recipient=B):
            return (f'asset evm:1:erc20:{address[2:]}\naction transfer\nrecipients {recipient}\npayment {cap}\ndaily {2*cap}\nsecond -\n')

        args = [*REVIEW, *PINS]
        deposit = request(vault.deposit(ETH, 10))
        redeem = request(vault.redeem(ETH, 9), nonce=129)
        with tempfile.TemporaryDirectory() as home, patch.dict(os.environ, SIGMOID_HOME=home):
            path = Path(home) / 'rules'
            enroll = ['policy', 'enroll', str(path)]
            path.write_text(header + token(A, 10) + native + 'minimum 5\n')
            self.refused(command(enroll), b'Invalid or non-canonical spending policy')
            path.write_text(header + token(A, 10, ROUTER) + native)
            self.ok(command(enroll))
            self.refused(command(args, deposit), b'recipient not allowed')
            self.refused(command(args, redeem), b'unknown asset')
            path.write_text(header + token(B, 9) + native)
            self.ok(command([*enroll, '--replace']))
            self.refused(command(args, deposit), b'unknown asset')
            path.write_text(header + token(A, 10) + token(B, 9) + native)
            self.ok(command([*enroll, '--replace']))
            self.refused(command(args, request(vault.deposit(ETH, 11))), b'payment exceeds cap')
            self.refused(command(args, request(vault.redeem(ETH, 10))), b'payment exceeds cap')
            self.refused(command(args, request(vault.deposit(ETH, 1), cap=4)), b'fee exceeds cap')
            grant = packet(call('approve(address,uint256)', ['address', 'uint256'], B, 10), A, nonce=127, kind='approve')
            for raw, flags in [(grant, []), (deposit, PINS), (redeem, PINS)]:
                code = self.ok(command([*REVIEW, *flags], raw))
                self.ok(command([*ETH_MAINNET, *flags, '--approve', code], raw))
            usage = self.ok(command(['policy', 'usage', ETH]))
            for token_address, charge in [(A, 20), (B, 9)]:
                asset = 'evm:1:erc20:' + token_address[2:]
                self.assertEqual(next(int(l.split()[2]) for l in usage.splitlines() if l.startswith(asset + ' ')), charge)
