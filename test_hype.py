import hashlib
import json
import os
from pathlib import Path
import tempfile
import time
import unittest
from unittest.mock import patch

from eth_account import Account
from hyperliquid.utils.signing import sign_spot_transfer_action

from check import PHRASE, check_substitution, command, invoke
from test_profiles import ETH


SIGN = ['hype', 'sign', '--network', 'testnet']
MAINNET = ['hype', 'sign', '--network', 'mainnet']
ACTION = {
    'type': 'spotSend',
    'hyperliquidChain': 'Testnet',
    'signatureChainId': '0x66eee',
    'destination': '0x1234567890abcdef1234567890abcdef12345678',
    'token': 'HYPE:0x7317beb7cceed72ef0b346074cc8e7ab',
    'amount': '1.23456789',
    'time': 1797033000123,
}
MAINNET_ACTION = dict(ACTION, hyperliquidChain='Mainnet', token='HYPE:0x0d01dc56dcaaca66ad901c959b4011ec')


class HyperCore(unittest.TestCase):
    def test_spot_send(self):
        # Official hyperliquid-python-sdk 0.24.1, sign_spot_transfer_action(testnet), m/44'/60'/0'/0/0.
        vectors = {
            1797033000123: {
                'r': '0x7e4a66320757c1d173b6934aff569aa2acead8b320dba0dec1dc973e3299636b',
                's': '0x4b5e8c9af564b3dc4ff915e13f1d8886e555ff6ed2f19304f800ed298e2a13a9',
                'v': 28,
            },
            2**64 - 1: {
                'r': '0x8c627ad969c749929c9ecb900493ff5d2e89c0e843e6d7e75f895c91a3f66aa1',
                's': '0x3751e6a8a66c433223dce7368851bc94b62acf8779b5e2ad4291e5370d039c3',
                'v': 27,
            },
        }
        for time, signature in vectors.items():
            with self.subTest(time=time):
                action = dict(ACTION, time=time)
                data = json.dumps(action, sort_keys=True).encode() + b'\n'
                result = invoke(SIGN, data)
                self.assertEqual(result.returncode, 0, result.stderr)
                request = json.loads(result.stdout)
                self.assertEqual(request, dict(action=action, nonce=time, signature=signature))
                self.assertIn(b'1.23456789 HYPE', result.stderr)
                self.assertIn(action['destination'].encode(), result.stderr)
                self.assertIn(f'nonce: {time}\n'.encode(), result.stderr)
                self.assertIn(f"Token: {action['token']}\n".encode(), result.stderr)

    def test_action_substitution(self):
        original = json.dumps(ACTION, indent=2).encode()
        for change in (dict(time=ACTION['time'] + 1), dict(amount='1.23456788'),
                       dict(destination='0x' + 'ab' * 20)):
            with self.subTest(change=change):
                replacement = json.dumps(dict(ACTION, **change), indent=2).encode()
                check_substitution(self, SIGN, original, replacement)

    def test_escaped_fields(self):
        data = json.dumps(ACTION).encode().replace(b'"amount"', b'"\\u0061mount"')
        result = invoke(SIGN, data.replace(b'1.23456789', b'1.2345678\\u0039'))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)['action'], ACTION)

    def test_rejects_unsafe_actions(self):
        valid = json.dumps(ACTION).encode()
        invalid = {
            'non-object': b'[]',
            'missing field': json.dumps({k: v for k, v in ACTION.items() if k != 'token'}).encode(),
            'duplicate escaped key': valid.replace(b'"type": "spotSend"', b'"\\u0074ime":1'),
            'extra escaped amount': valid[:-1] + b', "\\u0061mount":"2"}',
            'trailing object': valid + b'{}',
            'trailing NUL': valid + b'\0',
            'vertical tab': b'\x0b' + valid,
            'form feed': valid + b'\x0c',
            'unknown field': valid.replace(b'"token"', b'"asset"'),
            'non-ASCII action': valid.replace(b'spotSend', 'ųpotSend'.encode()),
            'escaped non-ASCII action': valid.replace(b'spotSend', b'\\u0173potSend'),
            'oversized action': valid.replace(b'{', b'{' + b' ' * 4096, 1),
            'exponent timestamp': valid.replace(b'1797033000123', b'1797033000123e0'),
            'exchange envelope': json.dumps(dict(action=ACTION, nonce=ACTION['time'])).encode(),
        }
        for label, change in {
            'wrong action': dict(type='sendAsset'),
            'mainnet action': dict(hyperliquidChain='Mainnet'),
            'wrong EIP-712 chain ID': dict(signatureChainId='0xa4b1'),
            'wrong token ID': dict(token='HYPE:0x0d01dc56dcaaca66ad901c959b4011ec'),
            'bad address': dict(destination='0x' + 'g' * 40),
            'address without prefix': dict(destination=ACTION['destination'][2:]),
            'negative amount': dict(amount='-1.2'),
            'zero amount': dict(amount='0.00000000'),
            'amount too precise': dict(amount='1.000000001'),
            'amount overflow': dict(amount='184467440737.09551616'),
            'amount not string': dict(amount=1.25),
            'nonce not integer': dict(time=str(ACTION['time'])),
            'nonce overflow': dict(time=2**64),
        }.items():
            invalid[label] = json.dumps(dict(ACTION, **change)).encode()
        for label, data in invalid.items():
            with self.subTest(label=label):
                result = invoke(SIGN, data)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertFalse(result.stdout)

    def test_mainnet_spot_send(self):
        # Official hyperliquid-python-sdk 0.24.1, sign_spot_transfer_action(mainnet), m/44'/60'/0'/0/0.
        signature = {
            'r': '0x3f507c77167a823084fea54a6a61e3c296a5b971a8a4a092c1fe8eb15efa1b34',
            's': '0x54be34ebeb488bf15a7e3098c3853b4f984a8cdd245a5633d0e99e7b743c50ce',
            'v': 28,
        }
        result = invoke(MAINNET, json.dumps(MAINNET_ACTION).encode())
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout), dict(action=MAINNET_ACTION, nonce=MAINNET_ACTION['time'],
                                                       signature=signature))
        self.assertIn(b'HyperCore Mainnet: send 1.23456789 HYPE to ', result.stderr)
        self.assertIn(b'EIP-712 signature chain ID: 0x66eee\n', result.stderr)
        self.assertIn(f"Token: {MAINNET_ACTION['token']}\n".encode(), result.stderr)
        self.assertIn(b'Review: hypercore:mainnet:spotSend  signer:', result.stderr)

    def test_rejects_cross_network_fields(self):
        for args, action, other in ((MAINNET, MAINNET_ACTION, ACTION), (SIGN, ACTION, MAINNET_ACTION)):
            for field, invalid, error in (
                ('hyperliquidChain', other['hyperliquidChain'], b'Expected HyperCore '),
                ('token', other['token'], b' HYPE token'),
                ('signatureChainId', '0x3e7', b'Expected signatureChainId 0x66eee'),
            ):
                with self.subTest(args=args, field=field):
                    data = json.dumps(dict(action, **{field: invalid})).encode()
                    result = invoke(args, data)
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertIn(error, result.stderr)
                    self.assertFalse(result.stdout)

    def test_wrong_scope_cannot_approve_mainnet(self):
        data = json.dumps(MAINNET_ACTION).encode()
        for scope in ('hypercore:testnet:spotSend', 'HYPE:999'):
            with self.subTest(scope=scope):
                frame = f'sigmoid-review-v1\n{scope}\n0x9858EfFD232B4033E47d90003D41EC34EcaEda94\n'.encode()
                code = hashlib.sha256(frame + data).hexdigest()
                result = command([*MAINNET, '--approve', code], data)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn(b'Approval mismatch', result.stderr)
                self.assertFalse(result.stdout)


class SpotPolicy(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.source = Path(temp.name) / 'rules'
        env = patch.dict(os.environ, SIGMOID_HOME=str(Path(temp.name) / 'state'))
        env.start()
        self.addCleanup(env.stop)
        Account.enable_unaudited_hdwallet_features()
        self.account = Account.from_mnemonic(PHRASE)

    def enroll(self, payment=123456789, daily=246913578, approver='-', second='-'):
        self.source.write_text(f'''version 1
network hype:testnet
signer {ETH}
fee 0
currency -
fiat-payment -
fiat-fee -
approver {approver}
asset hype:testnet:spot:7317beb7cceed72ef0b346074cc8e7ab
action transfer
recipients {ACTION["destination"]}
payment {payment}
daily {daily}
second {second}
''')
        result = command(['policy', 'enroll', str(self.source), '--replace'])
        self.assertEqual(result.returncode, 0, result.stderr)

    def review(self, data):
        result = command(['hype', 'review', *SIGN[2:]], data)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertRegex(result.stdout, rb'^[0-9a-f]{64}\n$')
        return result.stdout.strip().decode()

    def sign(self, data, code):
        result = command([*SIGN, '--approve', code], data)
        self.assertEqual(result.returncode, 0, result.stderr)
        action = json.loads(data)
        signature = sign_spot_transfer_action(self.account, action.copy(), False)
        self.assertEqual(json.loads(result.stdout), dict(action=action, nonce=action['time'], signature=signature))
        return result.stdout

    def refused(self, result, error):
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(error, result.stderr)
        self.assertFalse(result.stdout)

    def test_cap_replay_and_nonce(self):
        data = json.dumps(ACTION).encode()
        original = self.sign(data, self.review(data))
        self.enroll()
        code = self.review(data)
        self.assertEqual(self.sign(data, code), original)
        self.assertEqual(self.review(data), code)
        self.assertEqual(self.sign(data, code), original)
        later = json.dumps(dict(ACTION, time=ACTION['time'] + 1)).encode()
        new_code = self.review(later)
        self.assertNotEqual(new_code, code)
        self.refused(command([*SIGN, '--approve', code], later), b'Approval mismatch')
        self.sign(later, new_code)
        third = json.dumps(dict(ACTION, time=ACTION['time'] + 2, amount='0.00000001')).encode()
        self.refused(invoke(SIGN, third), b'daily limit exceeded')

    def test_precision_and_destination(self):
        self.enroll()
        data = json.dumps(dict(ACTION, amount='0.00000001')).encode()
        escaped = data.replace(b'0x1234', b'0x\\u0031234')
        self.assertEqual(self.sign(data, self.review(data)), self.sign(escaped, self.review(escaped)))
        self.enroll(payment=2**64 - 1, daily=2**256 - 1)
        largest = json.dumps(dict(ACTION, amount='184467440737.09551615')).encode()
        self.sign(largest, self.review(largest))
        usage = command(['policy', 'usage', ETH])
        self.assertEqual(usage.returncode, 0, usage.stderr)
        self.assertGreaterEqual(int(usage.stdout.split()[2]), 2**64 - 1)

    def test_refuse_substitutions(self):
        self.enroll()
        for change, error in (
            (dict(destination='0x' + 'ab' * 20), b'recipient not allowed'),
            (dict(destination=ACTION['destination'].replace('a', 'A')), b'lowercase'),
            (dict(amount='1.23456790'), b'payment exceeds cap'),
            (dict(amount='0.000000001'), b'eight decimal places'),
            (dict(token=MAINNET_ACTION['token']), b'HYPE token'),
            (dict(signatureChainId='0xa4b1'), b'signatureChainId'),
            (dict(fee=1), b'Invalid spotSend'),
        ):
            with self.subTest(change=change):
                self.refused(invoke(SIGN, json.dumps(dict(ACTION, **change)).encode()), error)
        self.refused(invoke(MAINNET, json.dumps(MAINNET_ACTION).encode()), b'wrong network')

    def test_approval_and_rules_change(self):
        phrase = 'legal winner thank year wave sausage worth useful legal winner thank yellow'
        pub = command(['policy', 'approver'], phrase=phrase)
        self.assertEqual(pub.returncode, 0, pub.stderr)
        self.enroll(approver=pub.stdout.decode().strip(), second=123456788)
        data = json.dumps(ACTION).encode()
        code = self.review(data)
        self.refused(command([*SIGN, '--approve', code], data), b'second approval required')
        attested = command(['policy', 'attest', code, str(int(time.time()) + 3600)], phrase=phrase)
        self.assertEqual(attested.returncode, 0, attested.stderr)
        path = Path(os.environ['SIGMOID_HOME']) / 'approvals' / f'{code}.attest'
        path.parent.mkdir()
        path.write_bytes(attested.stdout)
        self.sign(data, code)
        self.enroll()
        self.refused(command([*SIGN, '--approve', code], data), b'Approval mismatch')


if __name__ == '__main__':
    unittest.main()
