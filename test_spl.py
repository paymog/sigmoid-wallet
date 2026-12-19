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
from test_sol import check_policy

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
