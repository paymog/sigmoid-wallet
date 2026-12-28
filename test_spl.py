import base64
import struct
import unittest

from solders.compute_budget import set_compute_unit_limit, set_compute_unit_price
from solders.system_program import advance_nonce_account, authorize_nonce_account, transfer
from solders.hash import Hash
from solders.instruction import CompiledInstruction
from solders.message import Message
from solders.pubkey import Pubkey
from solders.transaction import Transaction

from check import command, invoke, check_substitution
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


NONCE = Pubkey.from_bytes(bytes([84]) * 32)


def nonce_args(account=NONCE, block=BLOCK):
    return ['sol', 'sign', '--network', 'devnet', '--nonce', str(account), '--nonce-value', str(block)]


def durable(account=NONCE, block=BLOCK, token=False, create=None, budget=0, amount=1, to=OWNER,
            authority=PAYER, order=None):
    advance = advance_nonce_account(dict(nonce_pubkey=account, authorized_pubkey=authority))
    system = advance.program_id
    sysvar = advance.accounts[1].pubkey
    keys = [PAYER, account]
    if token:
        keys.extend([ata(PAYER), ata(to), MINT, to, PROGRAM, system, sysvar])
    else:
        keys.extend([to, system, sysvar])
    if create is not None:
        keys.append(ASSOCIATED)
    settings = [set_compute_unit_limit(200000), set_compute_unit_price(6)][:budget]
    if settings:
        keys.append(settings[0].program_id)

    def compile_ix(ix):
        return CompiledInstruction(keys.index(ix.program_id), ix.data,
                                   bytes(keys.index(meta.pubkey) for meta in ix.accounts))

    ix = [compile_ix(advance), *map(compile_ix, settings)]
    if token:
        if create is not None:
            ix.append(CompiledInstruction(keys.index(ASSOCIATED), create, bytes([0, 3, 5, 4, 7, 6])))
        ix.append(CompiledInstruction(keys.index(PROGRAM), struct.pack('<BQB', 12, amount, 9), bytes([2, 4, 3, 0])))
    else:
        ix.append(compile_ix(transfer(dict(from_pubkey=PAYER, to_pubkey=to, lamports=amount))))
    if order == 'authorize':
        ix.insert(1, compile_ix(authorize_nonce_account(dict(nonce_pubkey=account, authorized_pubkey=PAYER,
                                                             new_authority=to))))
    elif order:
        ix = [ix[i] for i in order]
    msg = Message.new_with_compiled_instructions(1, 0, len(keys) - (4 if token else 3), keys, block, ix)
    return (b'nonce:spl:' if token else b'nonce:') + base64.b64encode(bytes(Transaction.new_unsigned(msg)))


class Durable(unittest.TestCase):
    def test_wire(self):
        for token, create in [(False, None), (True, None), (True, b''), (True, b'\x01')]:
            for budget in range(3):
                with self.subTest(token=token, create=create, budget=budget):
                    packet_bytes = durable(token=token, create=create, budget=budget)
                    signed = invoke(nonce_args(), packet_bytes)
                    self.assertEqual(signed.returncode, 0, signed.stderr)
                    tx = Transaction.from_bytes(base64.b64decode(signed.stdout))
                    tx.verify()
                    self.assertEqual(bytes(tx.message), base64.b64decode(packet_bytes.split(b':')[-1])[65:])
                    for item in (NONCE, BLOCK, OWNER, PAYER, 'does not expire', 'failed transaction',
                                 'Nonce authority (payer)', 'Nonce value'):
                        self.assertIn(str(item).encode(), signed.stderr)
                    self.assertNotIn(b'Recent blockhash:', signed.stderr)
                    if budget:
                        self.assertIn(b'Compute unit limit: 200000', signed.stderr)
                    if token:
                        for key in (MINT, ata(PAYER), ata(OWNER)):
                            self.assertIn(str(key).encode(), signed.stderr)

    def test_policy(self):
        check_policy(self, nonce_args(), durable(token=True, amount=100000), durable(token=True, amount=90000),
                     str(OWNER), [(durable(token=True, amount=100001), b'payment exceeds cap'),
                                  (durable(token=True, to=NONCE), b'Invalid durable')], MINT)
        check_cost(self, nonce_args(), durable(token=True, create=b'\x01', budget=2), 2044282, [],
                   MINT, durable(token=True, create=b'', budget=2))
        check_cost(self, nonce_args(), durable(budget=2), 5002, [], variant=durable())

    def test_refusals(self):
        args = nonce_args()
        data = durable()
        raw = base64.b64decode(data[6:])
        for bad in [durable(order=order) for order in ((0, 0, 1), (1, 0), (0, 1, 1), (1,), 'authorize')] + [
                durable(authority=OWNER), durable(amount=0), durable(amount=2**64-1), durable(token=True, amount=0),
                durable(to=NONCE), durable(to=PAYER), durable(token=True, to=PROGRAM), durable(to=Pubkey.default()),
                durable(to=Pubkey.from_string('SysvarRecentB1ockHashes11111111111111111111')),
                durable(to=set_compute_unit_limit(1).program_id, budget=1),
                durable(account=ata(OWNER), token=True), durable(token=True, to=NONCE), data[6:],
                b'nonce:' + packet(), *[b'nonce:' + base64.b64encode(b) for b in (
                    raw[:-1], raw + b'\0', raw[:65] + b'\2' + raw[66:], raw[:65] + b'\x80' + raw[65:] + b'\1')]]:
            result = invoke(args, bad)
            self.assertNotEqual(result.returncode, 0, bad)
            self.assertFalse(result.stdout)
        for flags, payload in [(nonce_args(MINT), data), (nonce_args(block=Hash.default()), data),
                               (args[:-2], data), (args, packet()), (args[:4] + ['--blockhash', str(BLOCK)], data),
                               (args[:4] + ['--blockhash', str(BLOCK)], data[6:])]:
            result = invoke(flags, payload)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(result.stdout)

    def test_modes(self):
        cases = [(nonce_args(), durable(token=True)), (nonce_args()[:4] + ['--blockhash', str(BLOCK)], packet(amount=1)),
                 (nonce_args(MINT), durable(account=MINT)), (nonce_args(block=Hash.default()), durable(block=Hash.default()))]
        for args, data in cases:
            result = command(['sol', 'review', *args[2:]], data)
            self.assertEqual(result.returncode, 0, result.stderr)
            for other, payload in cases:
                if args != other:
                    refused = command([*other, '--approve', result.stdout.decode().strip()], payload)
                    self.assertIn(b'Approval mismatch', refused.stderr)
                    self.assertFalse(refused.stdout)

    def test_each_byte(self):
        data = durable(budget=2)
        args = ['sol', 'review', *nonce_args()[2:]]
        original = command(args, data)
        self.assertEqual(original.returncode, 0, original.stderr)
        raw = bytearray(base64.b64decode(data[6:]))
        for i in range(65, len(raw)):
            raw[i] ^= 1
            result = command(args, b'nonce:' + base64.b64encode(raw))
            raw[i] ^= 1
            if result.returncode:
                self.assertFalse(result.stdout, i)
            else:
                self.assertNotEqual(result.stderr, original.stderr, i)
                self.assertNotEqual(result.stdout, original.stdout, i)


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
