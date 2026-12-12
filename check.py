import base64
import os
from pathlib import Path
import subprocess
import unittest

BINARY = Path(__file__).resolve().with_name('sigmoid')
PHRASE = 'abandon ' * 11 + 'about'
# embit 0.8.0, m/{84,86}'/1'/0'/0/0, RFC6979 without low-R grinding and BIP340 with zero aux.
PSBT = base64.b64decode('cHNidP8BAHsCAAAAAgEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAAAAAAD/////AgICAgICAgICAgICAgICAgICAgICAgICAgICAgICAgIAAAAAAP////8BBHQAAAAAAAAWABRzxdoKA9LQgDtzHwQkK7QM7S+LvAAAAAAAAQEfECcAAAAAAAAWABTQxKPvCemXtumeOX5Rj+PkGhGMoSIGAuerJTe11J6XAwmq4G6eSfNs4cn+u9ROyODRzKC0+cMZGHPF2gpUAACAAQAAgAAAAIAAAAAAAAAAAAABASsgTgAAAAAAACJRIDuCsrKpGFMV2m+A2l8G0EQNil4UV/qTOHwtkZyG7IeGIRZVNVyoPJc/HZfODjhDyF14kFrxa03FMbxIjlchLSMBFhkAc8XaClYAAIABAACAAAAAgAAAAAAAAAAAARcgVTVcqDyXPx2Xzg44Q8hdeJBa8WtNxTG8SI5XIS0jARYAAA==')
ECDSA = bytes.fromhex('30450221009abf456f0255263ad2d7f20984aa988464eead792a2a79f138bc962dd89992530220162d5ef340a17b23f4d87dd83cde04483319678ce9560a0f99d9191476cc69c101')
SCHNORR = bytes.fromhex('80afb51771fdcdaee64da7fd6de38d3c234ac1efcd7a3f9c670d703ea8539935e3c0fb03468951bc64a540993f0aec77dfea48475a971dcd8c5f48c59142da35')
SIGN = ['btc', 'sign', '--network', 'signet']


def run(args, psbt=PSBT, phrase=PHRASE):
    env = dict(os.environ, SIGMOID_MNEMONIC=phrase)
    env.pop('SIGMOID_PASSPHRASE', None)
    return subprocess.run([BINARY, *args], env=env, input=base64.b64encode(psbt) + b'\n',
                          capture_output=True, timeout=15)


class Signer(unittest.TestCase):
    def test_mixed(self):
        result = run(SIGN)
        self.assertEqual(result.returncode, 0, result.stderr)
        pub = PSBT.index(b'\x22\x06') + 2
        split = PSBT.index(b'\x00\x01\x01\x2b')
        partial = b'\x22\x02' + PSBT[pub:pub+33] + bytes([len(ECDSA)]) + ECDSA
        expected = PSBT[:split] + partial + PSBT[split:-2] + b'\x01\x13\x40' + SCHNORR + PSBT[-2:]
        self.assertEqual(result.stdout.strip(), base64.b64encode(expected))
        self.assertIn(b'29700 sat', result.stderr)
        self.assertIn(b'300 sat', result.stderr)

    def test_refusal(self):
        utxo = PSBT.index(b'\x01\x01\x1f')
        for label, psbt in {
            'missing UTXO': PSBT[:utxo] + PSBT[utxo+34:],
            'wrong script': PSBT.replace(b'\x00\x14\xd0', b'\x00\x14\xd1'),
            'wrong taproot key': PSBT.replace(b'\x51\x20\x3b', b'\x51\x20\x3c'),
            'negative fee': PSBT.replace(b'\x04\x74\x00', b'\x04\x76\x00'),
            'unowned': PSBT.replace(bytes.fromhex('73c5da0a'), bytes(4)),
            'weak sighash': PSBT[:utxo] + bytes.fromhex('01030482000000') + PSBT[utxo:],
            'malformed': PSBT[:-1],
        }.items():
            with self.subTest(label):
                result = run(SIGN, psbt)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertFalse(result.stdout)
                self.assertNotIn(PHRASE.encode(), result.stderr)

    def test_routing(self):
        for chain in ['eth', 'sol', 'ada', 'unknown']:
            with self.subTest(chain):
                result = run([chain, *SIGN[1:]])
                self.assertEqual(result.returncode, 2)
                self.assertFalse(result.stdout)
        for args in [SIGN[:-1] + ['mainnet'], ['btc', 'address', '--network', 'signet', '--path', "m/44'/60'/0'/0/0"]]:
            self.assertEqual(run(args).returncode, 1)
        self.assertEqual(run(SIGN, phrase='abandon ' * 11 + 'abandon').returncode, 1)


if __name__ == '__main__':
    unittest.main()
