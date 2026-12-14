import base64
import unittest

from check import check_substitution, command, invoke

ADDRESS = ['sol', 'address', '--network', 'devnet']
BLOCKHASH = '4wBqpZM9xaSheZzJSMawUKKwhdpChKbZ5eu5ky4Vigw'
SIGN = ['sol', 'sign', '--network', 'devnet', '--blockhash', BLOCKHASH]
PAYER = b'HAgk14JpMQLgt6rVgv7cBQFJWFto5Dqxi472uT3DKpqk'

# solders 0.29.0 Message.new_with_blockhash and MessageV0.try_compile, signed by VersionedTransaction.
MESSAGE = bytes.fromhex(
    '01000104f036276246a75b9de3349ed42b15e232f6518fc20f5fcd4f1d64e81f9bd258f7'
    '0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20'
    '2122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f40'
    + '00' * 32 + '0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20'
    '02030200010c02000000351cdcdf02000000030200020c02000000ffffffffffffffff'
)
V0 = b'\x80' + MESSAGE + b'\0'
UNSIGNED = b'\x01' + bytes(64)


class Solana(unittest.TestCase):
    def test_address(self):
        for path, address in [
            ([], PAYER),
            (['--path', "m/44'/501'/0'"], b'GjJyeC1r2RgkuoCWMyPYkCWSGSGLcz266EaAkLA27AhL'),
            (['--path', "m/44'/501'/2147483647'/1'"], b'7zhNq1zRzGkKLWwpC7LuvkHy3gxVcXdqLvk9FuifCBeK'),
        ]:
            with self.subTest(path=path):
                result = invoke(ADDRESS + path)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), address)

    def test_solders_transactions(self):
        for message, signature in [
            (MESSAGE, 'c8ca1a36684705253fea3f1bbcf4b7eca1a13b79f1aab9911f1b06cf9f49ddd25'
                      '70b1544fc29ec48306308700fd87393a5c819df0a768589b5992eb17b56c803'),
            (V0, '1e79fe467c9a109cc17923075015b35ee523f71737e14705d3dfc6ca0631d06b50'
                 '8987cd0f510d5c86b7ab307dc761731964d57192acad5f792452cec89f000b'),
        ]:
            with self.subTest(version=message[0]):
                result = invoke(SIGN, base64.b64encode(UNSIGNED + message) + b'\n')
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), base64.b64encode(b'\x01' + bytes.fromhex(signature) + message))
                self.assertIn(b'4wBqpZM9xaSheZzJSMawUKKwhdpChKbZ5eu5ky4Vigw  12345678901 lamports', result.stderr)
                self.assertIn(b'3ELeRTTg5W5hAYaEFznzFV1jknNFkjHqS8ytwvQEQP1Z  18446744073709551615 lamports', result.stderr)

    def test_blockhash_and_cluster(self):
        data = base64.b64encode(UNSIGNED + V0)
        main = ['sol', 'sign', '--network', 'mainnet']
        for args in (main, SIGN[:4], main + ['--blockhash', '1' * 32], SIGN[:-1] + ['1' * 32]):
            result = invoke(args, data)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b'blockhash', result.stderr)
            self.assertFalse(result.stdout)
        review = command(['sol', 'review', *SIGN[2:]], data)
        result = command(main + SIGN[4:] + ['--approve', review.stdout.strip().decode()], data)
        self.assertIn(b'Approval mismatch', result.stderr)
        self.assertFalse(result.stdout)

    def test_last_instruction_substitution(self):
        for message in (MESSAGE, V0):
            altered = message.replace(b'\xff' * 8, (2**64 - 2).to_bytes(8, 'little'))
            check_substitution(self, SIGN, base64.b64encode(UNSIGNED + message),
                               base64.b64encode(UNSIGNED + altered))

    def test_refuses_unsupported_transactions(self):
        for label, raw in {
            'bare message': MESSAGE,
            'overlong signature count': b'\x81\x00' + UNSIGNED[1:] + MESSAGE,
            'existing signature': b'\x01\x01' + UNSIGNED[2:] + MESSAGE,
            'unknown version': UNSIGNED + b'\x81' + MESSAGE + b'\0',
            'lookups': UNSIGNED + V0[:-1] + b'\x01' + bytes(32) + b'\x00\x00',
            'missing lookup count': UNSIGNED + V0[:-1],
            'trailing data': UNSIGNED + MESSAGE + b'\0',
            'truncated data': UNSIGNED + MESSAGE[:-1],
            'missing required signer': UNSIGNED + b'\x00' + MESSAGE[1:],
            'wrong payer': UNSIGNED + MESSAGE[:4] + b'\x00' + MESSAGE[5:],
            'readonly destination': UNSIGNED + MESSAGE[:2] + b'\x02' + MESSAGE[3:],
            'overlong key count': UNSIGNED + MESSAGE[:3] + b'\x84\x00' + MESSAGE[4:],
            'duplicate accounts': UNSIGNED + MESSAGE[:68] + MESSAGE[36:68] + MESSAGE[100:],
            'unknown program': UNSIGNED + MESSAGE[:100] + b'\x01' + MESSAGE[101:],
            'out-of-range program index': UNSIGNED + MESSAGE[:-34] + b'\x04' + MESSAGE[-33:],
            'wrong source': UNSIGNED + MESSAGE[:-32] + b'\x02' + MESSAGE[-31:],
            'out-of-range destination': UNSIGNED + MESSAGE[:-31] + b'\x04' + MESSAGE[-30:],
            'other system instruction': UNSIGNED + MESSAGE[:-29] + b'\x03' + MESSAGE[-28:],
            'blind signing': UNSIGNED + MESSAGE[:-35] + b'\x00',
        }.items():
            with self.subTest(label=label):
                result = invoke(SIGN, base64.b64encode(raw))
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertFalse(result.stdout)
        canonical = base64.b64encode(UNSIGNED + V0)
        for text in (b'@@@@', canonical[:-2] + b'B=', b'A' * 1648):
            result = invoke(SIGN, text)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertFalse(result.stdout)

    def test_refuses_invalid_paths(self):
        for path in ("m/44'/501'/0/0'", "m/44'/501'/2147483648'/0'", "m/44'/501'/00'/0'",
                     "m/44'/501'/0'/0'/", "m/44'/501'/0'/0'/0'", "m/44'/60'/0'/0'"):
            with self.subTest(path=path):
                result = invoke(ADDRESS + ['--path', path])
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertFalse(result.stdout)
