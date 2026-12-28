import base64
import os
from pathlib import Path
import tempfile
import time
import unittest
from unittest.mock import patch

from solders.compute_budget import request_heap_frame, set_compute_unit_limit, set_compute_unit_price
from solders.hash import Hash
from solders.message import Message
from solders.pubkey import Pubkey
from solders.system_program import transfer, TransferParams
from solders.transaction import Transaction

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
    '02030200010c02000000351cdcdf02000000030200020c0200000042d02320fdffffff'
)
V0 = b'\x80' + MESSAGE + b'\0'
UNSIGNED = b'\x01' + bytes(64)


def repeated():
    key = Pubkey.from_string(PAYER.decode())
    rows = [transfer(TransferParams(from_pubkey=key, to_pubkey=Pubkey.from_string(BLOCKHASH), lamports=n))
            for n in (12345678901, 18446744061363867714)]
    return bytes(Message.new_with_blockhash(rows, key, Hash.from_string(BLOCKHASH)))


def check_policy(test, args, data, later, recipients, invalid, mint=None):
    phrase = 'legal winner thank year wave sausage worth useful legal winner thank yellow'
    with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, SIGMOID_HOME=tmp + '/state'):
        def success(result):
            test.assertEqual(result.returncode, 0, result.stderr)
            return result.stdout

        def denied(result, why):
            test.assertNotEqual(result.returncode, 0, result.stderr)
            test.assertFalse(result.stdout)
            test.assertIn(why, result.stderr)

        review = ['sol', 'review', *args[2:]]
        expected = success(invoke(args, data))
        key = success(command(['policy', 'approver'], phrase=phrase)).decode().strip()
        rules = f'''version 1
network sol:devnet
signer {PAYER.decode()}
fee 5000
currency -
fiat-payment -
fiat-fee -
approver {key}
asset sol:devnet:native
action transfer
'''
        if mint:
            rules += f'''recipients any
payment 0
daily 50000
second -
asset sol:devnet:spl:{mint}
action transfer
'''
        rules += f'''recipients {recipients}
payment 100000
daily 150000
second 99999
'''
        source = Path(tmp) / 'rules'

        def enroll(text):
            source.write_text(text)
            success(command(['policy', 'enroll', str(source), '--replace']))

        enroll(rules.replace('fee 5000', 'fee 4999'))
        denied(command(review, data), b'fee exceeds cap')
        enroll(rules.replace('second 99999', 'second -'))
        old = success(command(review, data)).decode().strip()
        if not mint:
            v0 = base64.b64encode(UNSIGNED + b'\x80' + base64.b64decode(data)[65:] + b'\0')
            success(command(review, v0))
        enroll(rules)
        denied(command([*args, '--approve', old], data), b'Approval mismatch')
        for packet, reason in invalid:
            denied(command(review, packet), reason)
        result = command(review, data)
        code = success(result).decode().strip()
        test.assertIn(b'second approval required', result.stderr)
        sign = [*args, '--approve', code]
        denied(command(sign, data), b'second approval required')
        attestation = success(command(['policy', 'attest', code, str(int(time.time()) + 600)], phrase=phrase))
        approvals = Path(tmp) / 'state' / 'approvals'
        approvals.mkdir()
        (approvals / f'{code}.attest').write_bytes(attestation)
        test.assertEqual(success(command(sign, data)), expected)
        denied(command(review, later), b'daily limit exceeded')


def check_cost(test, args, data, fee, invalid, mint=None, variant=None):
    with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, SIGMOID_HOME=tmp + '/state'):
        review = ['sol', 'review', *args[2:]]
        source = Path(tmp) / 'rules'
        daily = fee if mint else fee + 1
        rules = f'''version 1
network sol:devnet
signer {PAYER.decode()}
fee {fee}
currency -
fiat-payment -
fiat-fee -
approver -
asset sol:devnet:native
action transfer
recipients any
payment 1
daily {daily}
second -
'''
        if mint:
            rules += f'''asset sol:devnet:spl:{mint}
action transfer
recipients any
payment 1
daily 10
second -
'''

        def enroll(cap):
            source.write_text(rules.replace(f'fee {fee}', f'fee {cap}'))
            result = command(['policy', 'enroll', str(source), '--replace'])
            test.assertEqual(result.returncode, 0, result.stderr)

        def refused(packet, reason=b''):
            result = command(review, packet)
            test.assertNotEqual(result.returncode, 0, result.stderr)
            test.assertFalse(result.stdout)
            test.assertIn(reason, result.stderr)

        unprotected = invoke(args, data)
        test.assertEqual(unprotected.returncode, 0, unprotected.stderr)
        test.assertIn(f'Total fee bound: {fee} lamports'.encode(), unprotected.stderr)
        enroll(fee - 1)
        refused(data, b'fee exceeds cap')
        enroll(fee)
        for packet in invalid:
            refused(packet)
        if variant:
            result = command(review, variant)
            test.assertEqual(result.returncode, 0, result.stderr)
        preview = command(review, data)
        test.assertEqual(preview.returncode, 0, preview.stderr)
        result = command([*args, '--approve', preview.stdout.decode().strip()], data)
        test.assertEqual(result.returncode, 0, result.stderr)
        test.assertEqual(preview.stderr, result.stderr + b'Spending policy: allowed\n')
        test.assertEqual(result.stdout, unprotected.stdout)
        signed = Transaction.from_bytes(base64.b64decode(result.stdout))
        signed.verify()
        test.assertEqual(bytes(signed.message), base64.b64decode(data.removeprefix(b'nonce:').removeprefix(b'spl:'))[65:])
        log = Path(tmp) / 'state' / 'usage' / f'{PAYER.decode()}.log'
        test.assertEqual(log.read_text().split()[2:4], ['1', str(fee)])
        if variant:
            refused(variant, b'daily limit exceeded')


class Solana(unittest.TestCase):
    def test_priority_fee(self):
        payer = Pubkey.from_string(PAYER.decode())
        ix = transfer(TransferParams(from_pubkey=payer, to_pubkey=Pubkey.from_string(BLOCKHASH), lamports=1))

        def packet(*prefix):
            msg = Message.new_with_blockhash([*prefix, ix], payer, Hash.from_string(BLOCKHASH))
            return base64.b64encode(bytes(Transaction.new_unsigned(msg)))

        limit = set_compute_unit_limit(200000)
        price = set_compute_unit_price(6)
        data = packet(limit, price)
        check_cost(self, SIGN, data, 5002, [
            packet(price), packet(limit, limit), packet(limit, price, price),
            packet(limit, request_heap_frame(32768)), packet(limit, set_compute_unit_price(11)),
            packet(limit, set_compute_unit_price(2**64 - 1)),
        ], variant=packet(limit, set_compute_unit_price(5)))

    def test_policy(self):
        def packet(second, dest=1, version=False):
            msg = bytearray(repeated() if dest == 1 else MESSAGE)
            msg[-25:-17] = (40000).to_bytes(8, 'little')
            msg[-8:] = second.to_bytes(8, 'little')
            return base64.b64encode(UNSIGNED + (b'\x80' + msg + b'\0' if version else msg))

        payer = Pubkey.from_string(PAYER.decode())
        ix = transfer(TransferParams(from_pubkey=payer, to_pubkey=Pubkey.from_string(BLOCKHASH), lamports=1))
        msg = Message.new_with_blockhash([set_compute_unit_price(1000000), ix], payer, Hash.from_string(BLOCKHASH))
        priority = base64.b64encode(bytes(Transaction.new_unsigned(msg)))
        check_policy(self, SIGN, packet(60000), packet(50000, version=True), BLOCKHASH, [
            (packet(60000, dest=2), b'recipient not allowed at payment 2'),
            (packet(60001), b'payment exceeds cap'),
            (packet(2**64 - 1, version=True), b'total with fee'),
            (priority, b'Expected a native SOL'),
        ])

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
            (MESSAGE, '3d3807812e1178cdd7cda03734730ace775349191c119d5270e87e3849bb8b7a'
                      '62168688d9e548e329775f5bc333a609627ef524c9a0c2c38946847ab46b6c07'),
            (V0, 'ad0e326338f27dcc1c0527bf40410d38d7810552febaef8b74cddecbdf2301b0'
                 '99d9f09453c423f36865a552662cc96245a226b170c9632251ef96dcbe99de0c'),
        ]:
            with self.subTest(version=message[0]):
                result = invoke(SIGN, base64.b64encode(UNSIGNED + message) + b'\n')
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), base64.b64encode(b'\x01' + bytes.fromhex(signature) + message))
                self.assertIn(b'4wBqpZM9xaSheZzJSMawUKKwhdpChKbZ5eu5ky4Vigw  12345678901 lamports', result.stderr)
                self.assertIn(b'3ELeRTTg5W5hAYaEFznzFV1jknNFkjHqS8ytwvQEQP1Z  18446744061363867714 lamports', result.stderr)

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

    def test_added_instruction_needs_new_approval(self):
        original = MESSAGE[:-8] + (2).to_bytes(8, 'little')
        expanded = original[:-35] + b'\x03' + original[-34:] + original[-17:]
        check_substitution(self, SIGN, base64.b64encode(UNSIGNED + original),
                           base64.b64encode(UNSIGNED + expanded))

    def test_last_instruction_substitution(self):
        for message in (MESSAGE, V0):
            altered = message.replace(MESSAGE[-8:], (18446744061363867713).to_bytes(8, 'little'))
            check_substitution(self, SIGN, base64.b64encode(UNSIGNED + message),
                               base64.b64encode(UNSIGNED + altered))

    def test_refuses_unsupported_transactions(self):
        for label, raw in {
            'bare message': MESSAGE,
            'overflow with fee': UNSIGNED + MESSAGE[:-8] + (18446744061363867715).to_bytes(8, 'little'),
            'overflow total': UNSIGNED + MESSAGE[:-8] + b'\xff'*8,
            'unused account': UNSIGNED + MESSAGE[:-14] + b'\x01' + MESSAGE[-13:],
            'payer destination': UNSIGNED + MESSAGE[:-14] + b'\x00' + MESSAGE[-13:],
            'second signer': UNSIGNED + b'\x02' + MESSAGE[1:],
            'hidden extra transfer': UNSIGNED + MESSAGE + MESSAGE[-17:],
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
