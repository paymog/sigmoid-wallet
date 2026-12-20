import base64
import struct
import unittest

from solders.hash import Hash
from solders.instruction import CompiledInstruction
from solders.message import Message
from solders.pubkey import Pubkey
from solders.transaction import Transaction

from check import invoke, check_substitution
from test_profiles import SOL
from test_sol import check_cost, check_policy

PROGRAM = Pubkey.from_string('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA')
ASSOCIATED = Pubkey.from_string('ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL')
PAYER = Pubkey.from_string(SOL.split(':')[3])
OWNER = Pubkey.from_bytes(bytes(range(1, 33)))
MINT = Pubkey.from_bytes(bytes([93])*32)
BLOCK = Hash.from_bytes(bytes(range(32)))


def ata(owner, mint=MINT):
    return Pubkey.find_program_address([bytes(owner), bytes(PROGRAM), bytes(mint)], ASSOCIATED)[0]


def packet(owner=OWNER, mint=MINT, amount=2**64-1, scale=9, block=BLOCK, change=None, repeat=1, opcode=12):
    keys = [PAYER, ata(PAYER, mint), ata(owner, mint), mint, owner, PROGRAM]
    if change:
        keys[change[0]] = change[1]
    ix = CompiledInstruction(5, struct.pack('<BQB', opcode, amount, scale), bytes([1, 3, 2, 0]))
    message = Message.new_with_compiled_instructions(1, 0, 3, keys, block, [ix]*repeat)
    return b'spl:' + base64.b64encode(bytes(Transaction.new_unsigned(message)))


class Token(unittest.TestCase):
    def test_account_rent(self):
        args = ['sol', 'sign', '--network', 'devnet', '--blockhash', str(BLOCK)]

        def create(owner=4, mint=3, dest=2, program=PROGRAM, data=b'', repeat=1, priority=False):
            keys = [PAYER, ata(PAYER), ata(OWNER), MINT, OWNER, program, Pubkey.default(), ASSOCIATED]
            account = CompiledInstruction(7, data, bytes([0, dest, owner, mint, 6, 5]))
            send = CompiledInstruction(5, struct.pack('<BQB', 12, 1, 9), bytes([1, 3, 2, 0]))
            instructions = [account]*repeat + [send]
            if priority:
                keys.append(Pubkey.from_string('ComputeBudget111111111111111111111111111111'))
                instructions[:0] = [CompiledInstruction(8, struct.pack('<BI', 2, 200000), b''),
                                    CompiledInstruction(8, struct.pack('<BQ', 3, 6), b'')]
            msg = Message.new_with_compiled_instructions(1, 0, len(keys) - 3, keys, BLOCK, instructions)
            return b'spl:' + base64.b64encode(bytes(Transaction.new_unsigned(msg)))

        token2022 = Pubkey.from_string('TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb')
        check_cost(self, args, create(), 2044280, [
            create(owner=0), create(mint=4), create(dest=1), create(repeat=2),
            create(program=token2022), create(data=b'\x02'),
        ], MINT, create(data=b'\x01'))
        priced = create(data=b'\x01', priority=True)
        altered = bytearray(base64.b64decode(priced[4:]))
        altered[65 + 36] ^= 1  # Change one byte of the source account.
        check_cost(self, args, priced, 2044282, [b'spl:' + base64.b64encode(altered)], MINT, create())

    def test_policy(self):
        args = ['sol', 'sign', '--network', 'devnet', '--blockhash', str(BLOCK)]
        other = Pubkey.from_bytes(bytes([33]) * 32)
        data = packet(amount=100000)
        raw = bytearray(base64.b64decode(data[4:]))
        raw[-12] = 4  # Authority account index.
        check_policy(self, args, data, packet(amount=90000), str(OWNER), [
            (packet(amount=100001), b'payment exceeds cap'),
            (packet(amount=2**64 - 1), b'payment exceeds cap'),
            (packet(owner=other, amount=1), b'recipient not allowed'),
            (packet(mint=other, amount=1), b'unknown asset'),
            (packet(change=(2, ata(other)), amount=1), b'Invalid SPL'),
            (b'spl:' + base64.b64encode(raw), b'Invalid SPL'),
            (packet(repeat=2, amount=1), b'single SPL'),
        ], MINT)

    def test_checked(self):
        args = ['sol', 'sign', '--network', 'devnet', '--blockhash', str(BLOCK)]
        unsigned = packet()
        result = invoke(args, unsigned)
        self.assertEqual(result.returncode, 0, result.stderr)
        signed = Transaction.from_bytes(base64.b64decode(result.stdout))
        signed.verify()
        self.assertEqual(bytes(signed.message), base64.b64decode(unsigned[4:])[65:])
        for item in (BLOCK, PAYER, MINT, OWNER, PROGRAM, ata(PAYER), ata(OWNER), 2**64-1, 'Decimals: 9'):
            self.assertIn(str(item).encode(), result.stderr)
        other = Pubkey.from_bytes(bytes([33])*32)
        for changed in (packet(owner=other), packet(mint=other), packet(amount=1), packet(scale=8)):
            check_substitution(self, args, unsigned, changed)
        for bad in (unsigned[4:], packet(repeat=2), packet(opcode=3), packet(amount=0),
                    packet(block=Hash.default()), *(packet(change=(i, other)) for i in range(6))):
            refused = invoke(args, bad)
            self.assertNotEqual(refused.returncode, 0, bad)
            self.assertFalse(refused.stdout)
