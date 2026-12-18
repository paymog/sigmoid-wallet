import hashlib
import base64
import errno
import fcntl
import os
from pathlib import Path
import select
import subprocess
import sys
import tempfile
import termios
import unittest

BINARY = Path(__file__).resolve().with_name('sigmoid')
PHRASE = 'abandon ' * 11 + 'about'
# embit 0.8.0, m/{84,86}'/1'/0'/0/0, RFC6979 without low-R grinding and BIP340 with zero aux.
PSBT = base64.b64decode('cHNidP8BAHsCAAAAAgEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAAAAAAD/////AgICAgICAgICAgICAgICAgICAgICAgICAgICAgICAgIAAAAAAP////8BBHQAAAAAAAAWABRzxdoKA9LQgDtzHwQkK7QM7S+LvAAAAAAAAQEfECcAAAAAAAAWABTQxKPvCemXtumeOX5Rj+PkGhGMoSIGAuerJTe11J6XAwmq4G6eSfNs4cn+u9ROyODRzKC0+cMZGHPF2gpUAACAAQAAgAAAAIAAAAAAAAAAAAABASsgTgAAAAAAACJRIDuCsrKpGFMV2m+A2l8G0EQNil4UV/qTOHwtkZyG7IeGIRZVNVyoPJc/HZfODjhDyF14kFrxa03FMbxIjlchLSMBFhkAc8XaClYAAIABAACAAAAAgAAAAAAAAAAAARcgVTVcqDyXPx2Xzg44Q8hdeJBa8WtNxTG8SI5XIS0jARYAAA==')
ECDSA = bytes.fromhex('30450221009abf456f0255263ad2d7f20984aa988464eead792a2a79f138bc962dd89992530220162d5ef340a17b23f4d87dd83cde04483319678ce9560a0f99d9191476cc69c101')
SCHNORR = bytes.fromhex('80afb51771fdcdaee64da7fd6de38d3c234ac1efcd7a3f9c670d703ea8539935e3c0fb03468951bc64a540993f0aec77dfea48475a971dcd8c5f48c59142da35')
SIGN = ['btc', 'sign', '--network', 'signet']


def command(args, data=b'', phrase=PHRASE, passphrase='', confirm=None):
    # Keep the controlling terminal separate from the transaction and signed output.
    master, slave = os.openpty()

    def attach():
        os.setsid()
        fcntl.ioctl(slave, termios.TIOCSCTTY, 0)

    with os.fdopen(master, 'rb+', buffering=0) as tty, os.fdopen(slave, 'rb') as child, \
            tempfile.TemporaryFile() as tx:
        saved = termios.tcgetattr(master)
        tx.write(data)
        tx.seek(0)
        with subprocess.Popen([BINARY, *args], stdin=tx, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              pass_fds=(slave,), preexec_fn=attach) as proc:
            child.close()
            output = b''
            prompts = [(b'Mnemonic: ', phrase), (b'Passphrase (optional): ', passphrase)]
            if confirm:
                prompts = [(b'Retype all words: ', confirm)]
            # TCSAFLUSH on macOS waits for the final terminal newline to drain.
            while True:
                if not select.select([tty], [], [], 15)[0]:
                    tty.close()
                    raise TimeoutError('No terminal response')
                try:
                    chunk = tty.read(4096)
                except OSError as e:
                    if e.errno != errno.EIO:
                        raise
                    break
                if not chunk:
                    break
                output += chunk
                if not prompts or not output.endswith(prompts[0][0]):
                    continue
                _, value = prompts.pop(0)
                if confirm:
                    value = confirm(output.splitlines()[-2].decode())
                if termios.tcgetattr(master)[3] & termios.ECHO:
                    tty.close()
                    raise AssertionError('Terminal echo enabled during secret input')
                tty.write(value.encode() + (b'' if value in ('\x03', '\x04') else b'\n'))
            stdout, stderr = proc.communicate(timeout=15)
            if termios.tcgetattr(master) != saved:
                raise AssertionError('Terminal settings not restored')
            if confirm and (stdout or (len(output.splitlines()) > 1 and output.splitlines()[1] in stderr)):
                raise AssertionError('Generated secret on redirected stream')
            for secret in (phrase, passphrase):
                if secret and secret.encode() in output + stdout + stderr:
                    raise AssertionError('Secret echoed by signer')
            return subprocess.CompletedProcess(proc.args, proc.returncode, stdout, stderr)


def invoke(args, data=b'', phrase=PHRASE, passphrase=''):
    if args[1] != 'sign':
        return command(args, data, phrase, passphrase)
    review = command([args[0], 'review', *args[2:]], data, phrase, passphrase)
    if review.returncode:
        return review
    signed = command([*args, '--approve', review.stdout.strip().decode()], data, phrase, passphrase)
    if not signed.returncode and signed.stderr != review.stderr:
        raise AssertionError('Signing displayed different details than review')
    return signed


def check_substitution(test, args, original, replacement):
    review_args = [args[0], 'review', *args[2:]]
    before = command(review_args, original)
    after = command(review_args, replacement)
    for result in (before, after):
        test.assertEqual(result.returncode, 0, result.stderr)
        test.assertRegex(result.stdout, rb'^[0-9a-f]{64}\n$')
    test.assertNotEqual(before.stderr, after.stderr)
    rejected = command([*args, '--approve', before.stdout.strip().decode()], replacement)
    test.assertNotEqual(rejected.returncode, 0)
    test.assertIn(b'Approval mismatch', rejected.stderr)
    if args[0] in ('eth', 'hype'):
        from eth_account import Account
        Account.enable_unaudited_hdwallet_features()
        private = bytes(Account.from_mnemonic(PHRASE).key)
        for result in (before, rejected):
            streams = result.stdout + result.stderr
            if private in streams or private.hex().encode() in streams.lower():
                raise AssertionError('Private key in signer output')
    test.assertFalse(rejected.stdout)


def run(args, psbt=PSBT, phrase=PHRASE):
    return invoke(args, base64.b64encode(psbt) + b'\n', phrase)


class Signer(unittest.TestCase):
    def test_create(self):
        from eth_account import Account
        Account.enable_unaudited_hdwallet_features()
        for count in (12, 24):
            captured = []

            def confirm(words):
                self.assertEqual(len(words.split()), count)
                captured.append(words)
                return words

            created = command(['create', str(count)], confirm=confirm)
            self.assertEqual(created.returncode, 0)
            self.assertFalse(created.stderr)
            address = command(['eth', 'address', '--network', 'mainnet'], phrase=captured[0])
            self.assertEqual(address.stdout.decode().strip(), Account.from_mnemonic(captured[0]).address)
        for answer in ('wrong words', '\x03'):
            prompted = []
            result = command(['create', '12'], confirm=lambda words: prompted.append(True) or answer)
            self.assertEqual(prompted, [True])
            self.assertNotEqual(result.returncode, 0)
        for count in ('12', '18'):
            result = subprocess.run([BINARY, 'create', count], start_new_session=True,
                                    capture_output=True, timeout=15)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(result.stdout)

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

    def test_matching_code_cannot_override_validation(self):
        prefix = (b'sigmoid-review-v1\nbtc:signet\n'
                  b'03d902f35f560e0470c63313c7369168d9d7df2d49bf295fd9fb7cb109ccee0494\n')
        valid = base64.b64encode(PSBT)
        review = command(['btc', 'review', *SIGN[2:]], valid)
        self.assertEqual(review.stdout.strip().decode(), hashlib.sha256(prefix + valid).hexdigest())
        invalid = base64.b64encode(PSBT.replace(b'\x04\x74\x00', b'\x04\x76\x00'))
        code = hashlib.sha256(prefix + invalid).hexdigest()
        signed = command([*SIGN, '--approve', code], invalid)
        self.assertEqual(signed.returncode, 1)
        self.assertIn(b'Outputs exceed inputs', signed.stderr)
        self.assertFalse(signed.stdout)

    def test_base64_pad_bits(self):
        canonical = base64.b64encode(PSBT)
        alias = canonical[:-3] + b'B=='
        self.assertEqual(base64.b64decode(alias), PSBT)
        result = command(['btc', 'review', *SIGN[2:]], alias)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(result.stdout)

    def test_amount_substitution(self):
        cheaper = PSBT.replace(bytes.fromhex('0474000000000000'), bytes.fromhex('0374000000000000'), 1)
        check_substitution(self, SIGN, base64.b64encode(PSBT), base64.b64encode(cheaper))

    def test_uncommitted_fee_estimate(self):
        fingerprint = bytes.fromhex('73c5da0a')
        # The Taproot input belongs to someone else. BIP143 cannot bind its supplied value.
        other = PSBT.replace(fingerprint + b'\x56', bytes(4) + b'\x56')
        for value in (20000, 20100):
            psbt = other.replace((20000).to_bytes(8, 'little'), value.to_bytes(8, 'little'))
            review = run(['btc', 'review', '--network', 'signet'], psbt)
            self.assertNotEqual(review.returncode, 0)
            self.assertIn(b'BIP143 requires full previous transactions', review.stderr)
            self.assertFalse(review.stdout)

        start = other.index(b'\x01\x01\x2b')
        output = other[start+3:start+3+43]
        previous = (bytes.fromhex('0200000001') + b'\x03' * 32 + bytes(5)
                    + bytes.fromhex('ffffffff01') + output + bytes(4))
        txid = hashlib.sha256(hashlib.sha256(previous).digest()).digest()
        full = other[:start] + b'\x01\x00' + bytes([len(previous)]) + previous + other[start:]
        verified = full.replace(b'\x02' * 32, txid, 1)
        approved = run(SIGN, verified)
        self.assertEqual(approved.returncode, 0, approved.stderr)
        self.assertIn(b'300 sat', approved.stderr)
        self.assertNotEqual(run(SIGN, full).returncode, 0)

        # Taproot ALL commits to the supplied value of the skipped SegWit input.
        tap_only = PSBT.replace(fingerprint + b'\x54', bytes(4) + b'\x54')
        result = run(SIGN, tap_only)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(base64.b64decode(result.stdout), tap_only[:-2] + b'\x01\x13\x40' + SCHNORR + tap_only[-2:])

    def test_network_binding(self):
        data = base64.b64encode(PSBT)
        review = command(['btc', 'review', '--network', 'signet'], data)
        self.assertRegex(review.stdout, rb'^[0-9a-f]{64}\n$')
        signed = command([*SIGN[:-1], 'regtest', '--approve', review.stdout.strip().decode()], data)
        self.assertIn(b'Approval mismatch', signed.stderr)
        self.assertFalse(signed.stdout)

    def test_refusal(self):
        utxo = PSBT.index(b'\x01\x01\x1f')
        pub = PSBT.index(b'\x22\x06') + 2
        partial = b'\x22\x02' + PSBT[pub:pub+33] + bytes([len(ECDSA)]) + ECDSA
        output = PSBT.index(bytes.fromhex('01047400000000000016'))
        for label, psbt in {
            'missing UTXO': PSBT[:utxo] + PSBT[utxo+34:],
            'wrong script': PSBT.replace(b'\x00\x14\xd0', b'\x00\x14\xd1'),
            'wrong taproot key': PSBT.replace(b'\x51\x20\x3b', b'\x51\x20\x3c'),
            'negative fee': PSBT.replace(b'\x04\x74\x00', b'\x04\x76\x00'),
            'unowned': PSBT.replace(bytes.fromhex('73c5da0a'), bytes(4)),
            'weak sighash': PSBT[:utxo] + bytes.fromhex('01030482000000') + PSBT[utxo:],
            'duplicate outpoint': PSBT.replace(b'\x02' * 32, b'\x01' * 32),
            'zero outputs': PSBT[:7] + b'\x5c' + PSBT[8:output] + b'\x00' + PSBT[output+32:-1],
            'existing final witness': PSBT[:utxo] + bytes.fromhex('01080100') + PSBT[utxo:],
            'existing partial signature': PSBT[:utxo] + partial + PSBT[utxo:],
            'malformed': PSBT[:-1],
        }.items():
            with self.subTest(label):
                result = run(SIGN, psbt)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertFalse(result.stdout)
                self.assertNotIn(PHRASE.encode(), result.stderr)

    def test_routing(self):
        for chain in ['ada', 'unknown']:
            with self.subTest(chain):
                result = run([chain, *SIGN[1:]])
                self.assertEqual(result.returncode, 2)
                self.assertFalse(result.stdout)
        for args in [SIGN[:-1] + ['unknown'], ['btc', 'address', '--network', 'signet', '--path', "m/44'/60'/0'/0/0"]]:
            self.assertEqual(run(args).returncode, 1)
        self.assertEqual(run(SIGN, phrase='abandon ' * 11 + 'abandon').returncode, 1)


class AccountChains(unittest.TestCase):
    def test_eip55(self):
        # eth-account 0.13.7 with the public BIP39 test phrase.
        for chain, net in [('eth', 'sepolia'), ('hype', 'testnet')]:
            args = [chain, 'address', '--network', net]
            for path, password, expected in [
                ([], '', b'0x9858EfFD232B4033E47d90003D41EC34EcaEda94'),
                (['--path', "m/44'/60'/1'/0/7"], 'TREZOR', b'0x5bd4109971d86D8919745DcC3029BbDd3732005e'),
            ]:
                with self.subTest(chain=chain, path=path):
                    result = invoke(args + path, passphrase=password)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout.strip(), expected)

    def test_rejects_wrong_network_path_and_mnemonic(self):
        for chain, net in [('eth', 'sepolia'), ('hype', 'testnet'), ('sol', 'devnet')]:
            args = [chain, 'address', '--network', net]
            for argv, phrase in [
                (args[:-1] + ['unknown'], PHRASE),
                (args + ['--path', "m/84'/1'/0'/0/0"], PHRASE),
                (args + ['--path', "m/44'/60'/0'/0/2147483648"], PHRASE),
                (args, 'abandon ' * 11 + 'abandon'),
            ]:
                with self.subTest(argv=argv):
                    result = invoke(argv, phrase=phrase)
                    self.assertGreater(result.returncode, 0)
                    self.assertFalse(result.stdout)
                    self.assertNotIn(phrase.encode(), result.stderr)

    def test_aborted_secret_input(self):
        args = ['eth', 'address', '--network', 'mainnet']
        for value in ('\x03', '\x04', 'x' * 513):
            with self.subTest(length=len(value)):
                result = command(args, passphrase=value)
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse(result.stdout)

    def test_no_terminal_or_environment_fallback(self):
        args = [BINARY, 'eth', 'address', '--network', 'mainnet']
        result = subprocess.run(args, input=b'', capture_output=True, start_new_session=True,
                                env=dict(os.environ, SIGMOID_MNEMONIC=PHRASE), timeout=15)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(result.stdout)
        self.assertNotIn(PHRASE.encode(), result.stderr)


if __name__ == '__main__':
    if sys.argv[1:2] == ['btc']:
        data = sys.stdin.buffer.read() if sys.argv[2] in ('review', 'sign') else b''
        result = command(sys.argv[1:], data)
        sys.stdout.buffer.write(result.stdout)
        sys.stderr.buffer.write(result.stderr)
        sys.exit(result.returncode)
    unittest.main()
