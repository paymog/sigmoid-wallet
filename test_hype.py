import hashlib
import json
import unittest

from check import check_substitution, command, invoke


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


if __name__ == '__main__':
    unittest.main()
