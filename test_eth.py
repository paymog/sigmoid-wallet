import hashlib
import os
from pathlib import Path
import tempfile
import time
import unittest
from unittest.mock import patch

import rlp
from eth_utils import to_checksum_address

from test_profiles import ETH

from check import check_substitution, command, invoke

SEPOLIA = ['eth', 'sign', '--network', 'sepolia']
HYPEREVM = ['hype', 'sign', '--network', 'testnet']
ETH_MAINNET = ['eth', 'sign', '--network', 'mainnet']
HYPEREVM_MAINNET = ['hype', 'sign', '--network', 'mainnet']
TO = bytes.fromhex('12' * 20)
FIELDS = (
    bytes.fromhex('83aa36a7'), b'\x80', bytes.fromhex('8477359400'),
    bytes.fromhex('8506fc23ac00'), bytes.fromhex('825208'), b'\x94' + TO,
    bytes.fromhex('880de0b6b3a7640000'), b'\x80', b'\xc0',
)
# eth-account 0.13.7, check.PHRASE, m/44'/60'/0'/0/0.
SEPOLIA_SIGNED = (
    '02f87683aa36a78084773594008506fc23ac00825208941212121212121212121212121212121212121212'
    '880de0b6b3a764000080c001a01861212f199e66d97a6e0831422f2dabe17d08a20aeaafdf375b23f8323d4e53'
    'a024c475d87a7aaddee2ecd174230d1f75b56fc19afe2394fd6f7b4ff87e9d863d'
)
# This fixture has zero parity, a 31-byte s and a value above 64 bits.
HYPEREVM_UNSIGNED = bytes.fromhex(
    '02f8438203e682018b01028255f0941212121212121212121212121212121212121212'
    'a0800000000000000000000000000000000000000000000000000000000000000080c0'
)
HYPEREVM_SIGNED = (
    '02f8858203e682018b01028255f0941212121212121212121212121212121212121212'
    'a0800000000000000000000000000000000000000000000000000000000000000080c0'
    '80a0b9f3738668114142492c7efb6c2d49e4000a95fde31498e84ab4d5c25fb88d8d'
    '9f7de48f65fb9eac90cd7e258de2ac9b6bb5e43b32d80730555952dfb2f204d6'
)
ETH_MAINNET_SIGNED = (
    '02f873018084773594008506fc23ac00825208941212121212121212121212121212121212121212'
    '880de0b6b3a764000080c080a0fa6514ddf07e73a6ed3c6c160ed55e7953ee623ddbfd207fa356b37298615819'
    'a00f4da37d3d6fc519bfcb5ff5c22d32e9ee49eb2a4f8eb2bd33328788691ab266'
)
HYPEREVM_MAINNET_SIGNED = (
    '02f8758203e78084773594008506fc23ac00825208941212121212121212121212121212121212121212'
    '880de0b6b3a764000080c080a0fedaef083c3f8bffd248069185810d4a2716fe411cc1c9e87a53484069870ef1'
    'a02f8ba2fd1644bb1949fb6f79dab6c87d8628407e251ae9417de637d97ac51068'
)


def envelope(fields):
    body = b''.join(fields)
    length = bytes([0xc0 + len(body)]) if len(body) < 56 else bytes([0xf8, len(body)])
    return b'\x02' + length + body


ETH_MAINNET_UNSIGNED = envelope((b'\x01', *FIELDS[1:]))
HYPEREVM_MAINNET_UNSIGNED = envelope((b'\x82\x03\xe7', *FIELDS[1:]))


def text(raw):
    return ('0x' + raw.hex() + '\n').encode()


def check_policy(case, args, chain, contract=None, approval=False):
    phrase = 'legal winner thank year wave sausage worth useful legal winner thank yellow'
    recipient = bytes.fromhex('00' + 'ab' * 19)
    value = 2**200 + 42
    gas = 80000
    cap = 10**10
    fee = gas * cap
    net = f'evm:{chain}'
    asset = net + (':erc20:' + contract.hex() if contract else ':native')
    kind = 'approve' if approval else 'erc20'
    scope = f'{args[0].upper()}:{chain}' + (f':{kind}' if contract else '')

    def packet(to=recipient, units=value, nonce=1, limit=gas, price=cap, network=chain,
               target=contract, native=0, checksum=False, tip=2):
        selector = bytes.fromhex('095ea7b3' if approval else 'a9059cbb')
        data = selector + bytes(12) + to + units.to_bytes(32) if contract else b''
        fields = [network, nonce, tip, price, limit, target if contract else to, native if contract else units, data, []]
        raw = '02' + rlp.encode(fields).hex()
        if checksum:
            raw = raw.replace(to.hex(), to_checksum_address(to)[2:])
        return ((f'{kind}:0x' if contract else '0x') + raw).encode()

    def ok(result):
        case.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip().decode()

    def denied(result, reason):
        case.assertNotEqual(result.returncode, 0, result.stderr)
        case.assertFalse(result.stdout)
        case.assertIn(reason, result.stderr)

    review = [args[0], 'review', *args[2:]]
    with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, SIGMOID_HOME=tmp):
        unsigned = packet()
        overflow = packet(price=2**255)
        denied(invoke(args, overflow), b'EVM maximum fee exceeds 256 bits')
        signed = ok(invoke(args, unsigned))
        faster = packet(price=2 * cap, tip=3)
        check_substitution(case, args, unsigned, faster)
        replacement = invoke(args, faster)
        case.assertNotEqual(ok(replacement), signed)
        case.assertIn(f'Total fee bound: {2 * fee} wei'.encode(), replacement.stderr)
        approver = ok(command(['policy', 'approver'], phrase=phrase))
        rules = (f'version 1\nnetwork {net}\nsigner {ETH}\nfee {fee}\ncurrency -\nfiat-payment -\n'
                 f'fiat-fee -\napprover {approver}\nasset {asset}\naction transfer\n'
                 f'recipients 0x{recipient.hex()}\npayment {value}\ndaily {value + fee}\nsecond {value - 1}\n')
        if contract:
            rules += (f'asset {net}:native\naction transfer\nrecipients any\npayment 0\n'
                      f'daily {10 * fee}\nsecond -\n')
        path = Path(tmp) / 'input'
        enroll = ['policy', 'enroll', str(path)]
        path.write_text(rules.replace(f'fee {fee}', f'fee {fee + 1}'))
        ok(command(enroll))
        old = ok(command(review, unsigned))
        path.write_text(rules)
        digest = ok(command([*enroll, '--replace']))
        denied(command([*args, '--approve', old], unsigned), b'Approval mismatch')
        for data, reason in [
            (packet(to=TO), b'recipient not allowed'),
            (packet(units=value + 1), b'payment exceeds cap'),
            (packet(limit=gas + 1), b'fee exceeds cap'),
            (packet(limit=207391), b'fee exceeds cap'),
            (packet(price=cap + 1), b'fee exceeds cap'),
            (faster, b'fee exceeds cap'),
            (packet(network=1), b'chain ID'),
        ]:
            denied(invoke(args, data), reason)
        if chain == 998 and not contract:
            system = b'\x22' * 20
            denied(invoke(args, packet(to=system, units=10**10)), b'recipient not allowed')
            path.write_text(rules.replace(recipient.hex(), system.hex()))
            ok(command([*enroll, '--replace']))
            denied(invoke(args, packet(to=system, units=(value // 10**10 + 1) * 10**10)), b'payment exceeds cap')
            path.write_text(rules)
            digest = ok(command([*enroll, '--replace']))
        if contract:
            denied(invoke(args, packet(target=TO)), b'unknown asset')
            denied(invoke(args, packet(target=b'')), b'destination')
            denied(invoke(args, packet(native=1)), b'canonical ERC-20')
        denied(invoke(args, overflow), b'EVM maximum fee exceeds 256 bits')
        facts = (f'facts 1\nnetwork {net}\nsigner {ETH}\naction transfer\nasset {asset}\n'
                 f'fee {fee}\nrecipient 0x{recipient.hex()}\namount {value}\n')
        frame = f'sigmoid-review-v1\n{scope}\n{ETH}\n{digest}\n{len(facts)}\n{facts}'.encode()
        mixed = packet(checksum=True)
        case.assertNotEqual(mixed, unsigned)
        for data in (mixed, unsigned):
            code = ok(command(review, data))
            case.assertEqual(code, hashlib.sha256(frame + data).hexdigest())
        approve = [*args, '--approve', code]
        denied(command(approve, unsigned), b'second approval required')
        denied(command(approve, packet(nonce=2)), b'Approval mismatch')
        proof = ok(command(['policy', 'attest', code, str(int(time.time()) + 3600)], phrase=phrase))
        approvals = Path(tmp) / 'approvals'
        approvals.mkdir(exist_ok=True)
        (approvals / f'{code}.attest').write_text(proof + '\n')
        case.assertEqual(ok(command(approve, unsigned)), signed)
        usage = ok(command(['policy', 'usage', ETH]))
        used = next(line.split()[2] for line in usage.splitlines() if line.startswith(asset + ' '))
        case.assertGreaterEqual(int(used), value)
        denied(invoke(args, packet(nonce=2)), b'daily limit exceeded')
        if approval:
            revoke = packet(to=TO, units=0, nonce=3)
            path.write_text(rules.replace(f'payment {value}', 'payment 0'))
            ok(command([*enroll, '--replace']))
            revoke_code = ok(command(review, revoke))
            ok(command([*args, '--approve', revoke_code], revoke))
            after = ok(command(['policy', 'usage', ETH]))
            case.assertEqual(next(line for line in after.splitlines() if line.startswith(asset + ' ')),
                             next(line for line in usage.splitlines() if line.startswith(asset + ' ')))
            denied(invoke(args, packet(to=TO, units=0, limit=gas + 1)), b'fee exceeds cap')
        path.write_text(rules.replace(f'fee {fee}', f'fee {2 * fee}').replace(f'daily {value + fee}', f'daily {value + 2 * fee}'))
        ok(command([*enroll, '--replace']))
        denied(invoke(args, faster), b'daily limit exceeded')


class EvmSigner(unittest.TestCase):
    def test_deposit(self):
        system = b'\x22' * 20
        maximum = (2**256 - 1) // 10**10 * 10**10
        for args, chain in [(HYPEREVM, 998), (HYPEREVM_MAINNET, 999), (SEPOLIA, 11155111)]:
            for amount in (0, 1, 10**10, maximum, maximum + 1):
                packet = text(b'\x02' + rlp.encode([chain, 0, 1, 2, 22804, system, amount, b'', []]))
                result = invoke(args, packet)
                if chain == 11155111:
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertNotIn(b'HyperCore', result.stderr)
                elif amount == 0 or amount % 10**10:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse(result.stdout)
                    self.assertIn(b'burn the remainder', result.stderr)
                else:
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertIn(f'HyperCore spot account of the signing address: {ETH}\nHyperCore holds the amount in escrow'.encode(), result.stderr)
                    self.assertIn(f'{amount} wei'.encode(), result.stderr)

    def test_policy(self):
        for args, chain in [(SEPOLIA, 11155111), (HYPEREVM, 998)]:
            with self.subTest(chain=chain):
                check_policy(self, args, chain)

    def test_cancellation(self):
        sender = bytes.fromhex(ETH[2:])
        fee = 21000 * 20
        notice = b'Sends no funds. If it confirms first, it replaces any other payment with nonce 7.'

        def packet(to=sender, value=0, data=b'', price=20, chain=11155111):
            return b'0x02' + rlp.encode([chain, 7, 3, price, 21000, to, value, data, []]).hex().encode()

        def ok(result):
            self.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout.strip().decode()

        def refused(result, reason):
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(result.stdout)
            self.assertIn(reason, result.stderr)

        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, SIGMOID_HOME=tmp):
            cancel = packet()
            for data in [packet(value=1), packet(to=TO)]:
                result = invoke(SEPOLIA, data)
                ok(result)
                self.assertNotIn(b'Sends no funds', result.stderr)
            call = invoke(SEPOLIA, packet(data=b'\0'))
            refused(call, b'empty calldata')
            self.assertNotIn(b'Sends no funds', call.stderr)
            for price in (10, 15):
                check_substitution(self, SEPOLIA, packet(TO, 1, price=price), cancel)
            asset = 'evm:11155111:native'
            path = Path(tmp) / 'input'
            path.write_text(f'version 1\nnetwork evm:11155111\nsigner {ETH}\nfee {2 * fee}\n'
                            f'currency -\nfiat-payment -\nfiat-fee -\napprover -\nasset {asset}\n'
                            f'action transfer\nrecipients 0x{"ab" * 20}\npayment 0\ndaily {2 * fee}\nsecond -\n')
            digest = ok(command(['policy', 'enroll', str(path)]))
            refused(invoke(SEPOLIA, packet(value=1)), b'recipient not allowed')
            refused(invoke(SEPOLIA, packet(to=TO)), b'recipient not allowed')
            refused(invoke(SEPOLIA, packet(price=41)), b'fee exceeds cap')
            self.assertNotEqual(invoke(HYPEREVM, packet(chain=998)).returncode, 0)
            facts = (f'facts 1\nnetwork evm:11155111\nsigner {ETH}\naction transfer\nasset {asset}\nfee {fee}\n')
            frame = f'sigmoid-review-v1\nETH:11155111\n{ETH}\n{digest}\n{len(facts)}\n{facts}'.encode()
            code = hashlib.sha256(frame + cancel).hexdigest()
            explain = ['policy', 'explain', ETH]
            self.assertEqual(ok(command([*explain, code], facts.encode())), 'allowed')
            signed = command([*SEPOLIA, '--approve', code], cancel)
            ok(signed)
            self.assertIn(notice, signed.stderr)
            refused(command([*SEPOLIA, '--approve', code], packet(price=30)), b'Approval mismatch')
            refused(invoke(SEPOLIA, packet(price=30)), b'daily limit exceeded')
            refused(command(explain, facts.replace(str(fee), str(21000 * 30)).encode()), b'daily limit exceeded')
            self.assertEqual(ok(command(['policy', 'usage', ETH])), f'{asset} used {fee} daily {2 * fee}')

    def test_approval_binds_key_and_request(self):
        unsigned = text(envelope(FIELDS))
        reviewed = command(['eth', 'review', *SEPOLIA[2:]], unsigned)
        self.assertEqual(reviewed.returncode, 0, reviewed.stderr)
        frame = b'sigmoid-review-v1\nETH:11155111\n0x9858EfFD232B4033E47d90003D41EC34EcaEda94\n'
        code = hashlib.sha256(frame + unsigned.strip()).hexdigest()
        self.assertEqual(reviewed.stdout, code.encode() + b'\n')
        signed = command([*SEPOLIA, '--approve', code], unsigned)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        self.assertEqual(signed.stdout, text(bytes.fromhex(SEPOLIA_SIGNED)))
        self.assertIn(b'1000000000000000000 wei', reviewed.stderr)
        self.assertIn(b'Nonce', reviewed.stderr)
        changed = text(envelope((FIELDS[0], b'\x01', *FIELDS[2:])))
        for args, data in [
            (SEPOLIA, unsigned),
            ([*SEPOLIA, '--approve', code[:-1]], unsigned),
            ([*SEPOLIA, '--approve', code], changed),
            ([*SEPOLIA, '--path', "m/44'/60'/0'/0/1", '--approve', code], unsigned),
        ]:
            with self.subTest(args=args):
                result = command(args, data)
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse(result.stdout)

    def test_destination_substitution(self):
        for args, raw in [(SEPOLIA, envelope(FIELDS)), (HYPEREVM, HYPEREVM_UNSIGNED)]:
            with self.subTest(args=args):
                check_substitution(self, args, text(raw), text(raw.replace(TO, bytes.fromhex('ab' * 20))))

    def test_sign(self):
        for args, unsigned, signed, network, scope, amount, gas, tip, cap in (
            (SEPOLIA, envelope(FIELDS), SEPOLIA_SIGNED, 'Ethereum Sepolia', 'ETH:11155111',
             10**18, 21000, 2*10**9, 30*10**9),
            (HYPEREVM, HYPEREVM_UNSIGNED, HYPEREVM_SIGNED, 'HyperEVM Testnet', 'HYPE:998',
             1 << 255, 22000, 1, 2),
            (ETH_MAINNET, ETH_MAINNET_UNSIGNED, ETH_MAINNET_SIGNED, 'Ethereum Mainnet', 'ETH:1',
             10**18, 21000, 2*10**9, 30*10**9),
            (HYPEREVM_MAINNET, HYPEREVM_MAINNET_UNSIGNED, HYPEREVM_MAINNET_SIGNED, 'HyperEVM Mainnet', 'HYPE:999',
             10**18, 21000, 2*10**9, 30*10**9),
        ):
            with self.subTest(args=args):
                result = invoke(args, data=text(unsigned))
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, text(bytes.fromhex(signed)))
                self.assertIn(('Destination: 0x' + TO.hex() + '\n').encode(), result.stderr)
                self.assertIn(f'Network: {network} chain ID: {scope.split(":")[1]}\n'.encode(), result.stderr)
                self.assertIn(f'Review: {scope}  signer:'.encode(), result.stderr)
                self.assertIn(f': {amount} wei\n'.encode(), result.stderr)
                self.assertIn(f'Gas limit: {gas}\n'.encode(), result.stderr)
                self.assertIn(f'Max priority fee: {tip} wei/gas\n'.encode(), result.stderr)
                self.assertIn(f'Max fee: {cap} wei/gas\n'.encode(), result.stderr)
                self.assertIn(f'Total fee bound: {gas * cap} wei\n'.encode(), result.stderr)

    def test_review_numeric_and_address_boundaries(self):
        recipient = bytes(18) + b'\xab\x01'
        for amount, encoded in [(0, b'\x80'), (2**256 - 1, b'\xa0' + b'\xff' * 32)]:
            with self.subTest(amount=amount):
                raw = envelope((*FIELDS[:5], b'\x94' + recipient, encoded, *FIELDS[7:]))
                result = command(['eth', 'review', *SEPOLIA[2:]], b'0x' + raw.hex().upper().encode())
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn(f'Destination: 0x{recipient.hex()}\n'.encode(), result.stderr)
                self.assertIn(f'Amount (ETH): {amount} wei\n'.encode(), result.stderr)

    def test_wrong_network(self):
        for args, unsigned in (
            (SEPOLIA, HYPEREVM_UNSIGNED), (HYPEREVM, envelope(FIELDS)),
            (ETH_MAINNET, envelope(FIELDS)), (SEPOLIA, ETH_MAINNET_UNSIGNED),
            (HYPEREVM_MAINNET, HYPEREVM_UNSIGNED), (HYPEREVM, HYPEREVM_MAINNET_UNSIGNED),
            (ETH_MAINNET, HYPEREVM_MAINNET_UNSIGNED), (HYPEREVM_MAINNET, ETH_MAINNET_UNSIGNED),
        ):
            with self.subTest(args=args):
                result = invoke(args, data=text(unsigned))
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertFalse(result.stdout)
                self.assertIn(b'chain ID', result.stderr)

    def test_testnet_scope_cannot_approve_mainnet(self):
        for scope, args, unsigned in (
            ('ETH:11155111', ETH_MAINNET, ETH_MAINNET_UNSIGNED),
            ('HYPE:998', HYPEREVM_MAINNET, HYPEREVM_MAINNET_UNSIGNED),
        ):
            with self.subTest(args=args):
                data = text(unsigned)
                frame = f'sigmoid-review-v1\n{scope}\n0x9858EfFD232B4033E47d90003D41EC34EcaEda94\n'.encode()
                code = hashlib.sha256(frame + data.strip()).hexdigest()
                result = command([*args, '--approve', code], data)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn(b'Approval mismatch', result.stderr)
                self.assertFalse(result.stdout)

    def test_refuses_malformed_transfers(self):
        unsigned = envelope(FIELDS)
        malformed = {
            'missing prefix': text(unsigned)[2:],
            'odd hex length': b'0x020\n',
            'non-hex': b'0x02zz\n',
            'wrong type': text(b'\x01' + unsigned[1:]),
            'not a list': text(b'\x02\x80'),
            'overlong list': text(bytes([2, 0xf8, len(unsigned) - 2]) + unsigned[2:]),
            'overlong list length': text(bytes([2, 0xf9, 0, len(unsigned) - 2]) + unsigned[2:]),
            'truncated': text(unsigned[:-1]),
            'trailing byte': text(unsigned + b'\x80'),
            'extra field': text(envelope(FIELDS + (b'\x80',))),
            'missing field': text(envelope(FIELDS[:-1])),
        }
        for label, index, field in (
            ('literal zero', 1, b'\x00'),
            ('padded integer', 1, b'\x82\x00\x80'),
            ('nonminimal byte', 1, b'\x81\x01'),
            ('overlong string', 1, b'\xb8\x01\x80'),
            ('integer as list', 1, b'\xc0'),
            ('nonce overflow', 1, b'\x89\x01' + bytes(8)),
            ('nonce limit', 1, b'\x88' + b'\xff' * 8),
            ('priority fee overflow', 2, b'\xa1\x01' + bytes(32)),
            ('priority fee above cap', 3, b'\x01'),
            ('max fee overflow', 3, b'\xa1\x01' + bytes(32)),
            ('gas below intrinsic cost', 4, b'\x82\x52\x07'),
            ('gas overflow', 4, b'\x89\x01' + bytes(8)),
            ('creation', 5, b'\x80'),
            ('short destination', 5, b'\x93' + TO[:-1]),
            ('amount overflow', 6, b'\xa1\x01' + bytes(32)),
            ('call data', 7, b'\x01'),
            ('access list', 8, b'\xd7\xd6\x94' + TO + b'\xc0'),
            ('access list as string', 8, b'\x80'),
        ):
            malformed[label] = text(envelope(FIELDS[:index] + (field,) + FIELDS[index + 1:]))
        for label, data in malformed.items():
            with self.subTest(label=label):
                result = invoke(SEPOLIA, data=data)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertFalse(result.stdout)


if __name__ == '__main__':
    unittest.main()
