import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch

from embit import bip32, bip39, ec

from test_profiles import ETH
from check import PSBT, SIGN, command
import rlp
import test_eth as eth
import test_hype as hype

SIGNER = '03d902f35f560e0470c63313c7369168d9d7df2d49bf295fd9fb7cb109ccee0494'
REVIEW = ['btc', 'review', *SIGN[2:]]
DATA = base64.b64encode(PSBT)
FACTS = (f'facts 1\nnetwork btc:signet\nsigner {SIGNER}\naction transfer\nasset btc:signet\n'
         'fee 5000\nrecipient alice\namount 100000\n')
RULES = f'''version 1
network btc:signet
signer {SIGNER}
fee 5000
currency -
fiat-payment -
fiat-fee -
approver -
asset btc:signet
action transfer
recipients any
payment 100000
daily 200000
second -
'''


class Policy(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name) / 'state'
        self.path = self.home / 'policy' / SIGNER / 'btc-signet.rules'
        self.source = Path(tmp.name) / 'input'
        env = patch.dict(os.environ, SIGMOID_HOME=str(self.home))
        env.start()
        self.addCleanup(env.stop)

    def enroll(self, text, *args):
        self.source.write_bytes(text.encode())
        return command(['policy', 'enroll', str(self.source), *args])

    def gate(self, code='review', facts=FACTS, text='request', own='ab' * 32):
        if facts is not None:
            self.source.write_text(facts)
        args = ['./gate-check', 'btc:signet', SIGNER, str(self.source) if facts is not None else '-', own, code]
        return subprocess.run(args, input=text.encode(), capture_output=True, timeout=10)

    def refused(self, reason, *args, **kwargs):
        result = self.gate(*args, **kwargs)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn(reason, result.stderr)
        self.assertFalse(result.stdout)

    def test_gate(self):
        frame = f'sigmoid-review-v1\nbtc:signet\n{SIGNER}\n'
        legacy = hashlib.sha256((frame + 'request').encode()).hexdigest()
        self.assertEqual(self.gate().stdout.decode().strip(), legacy)
        self.assertEqual(self.gate(legacy).stdout, b'signed\n')
        rules = RULES.replace('200000', '105000')
        digest = self.enroll(rules).stdout.decode().strip()
        log = self.home / 'usage' / f'{SIGNER}.log'
        review = self.gate()
        self.assertIn(b'Spending policy: allowed', review.stderr)
        code = review.stdout.decode().strip()
        bound = f'{frame}{digest}\n{len(FACTS)}\n{FACTS}request'
        self.assertEqual(code, hashlib.sha256(bound.encode()).hexdigest())
        other = self.gate(text='other').stdout.decode().strip()
        self.assertNotEqual(code, other)
        self.refused(b'Approval mismatch', legacy)
        self.refused(b'Approval mismatch', code, FACTS.replace('alice', 'bob'))
        self.refused(b'this route supplies no payment facts', facts=None)
        self.refused(b'this route supplies no payment facts', code, facts=None)
        self.assertEqual(log.read_bytes(), b'')
        self.assertEqual(self.gate(code).stdout, b'signed\n')
        first = log.read_text()
        self.assertRegex(first, rf'^\d+ btc:signet 100000 5000 {code}\n$')
        self.assertEqual(self.gate(code).stdout, b'signed\n')
        self.refused(b'daily limit exceeded', other, text='other')
        self.refused(b'daily limit exceeded', text='other')
        self.assertEqual(self.enroll(RULES, '--replace').returncode, 0)
        self.refused(b'Approval mismatch', code)
        self.assertEqual(log.read_text(), first)

    def test_shared_network_enrollment(self):
        for first, second in [('sol:mainnet', 'sol:devnet'), ('sol:devnet', 'sol:mainnet'),
                              ('btc:signet', 'btc:regtest'), ('btc:regtest', 'btc:signet')]:
            with self.subTest(first=first), patch.dict(os.environ, SIGMOID_HOME=str(self.home / first)):
                rules = RULES.replace('btc:signet', first)
                if first.startswith('sol:'):
                    rules = rules.replace('asset ' + first, 'asset ' + first + ':native')
                self.assertEqual(self.enroll(rules).returncode, 0)
                other = rules.replace(first, second)
                for flags in [(), ('--replace',)]:
                    result = self.enroll(other, *flags)
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertIn(f'Cannot enroll {second} with {first}'.encode(), result.stderr)
                    self.assertIn(b'separate mnemonic or account', result.stderr)
                self.assertIn(rules.encode(), command(['policy', 'show', SIGNER]).stdout)

    def test_old_bitcoin_networks(self):
        self.assertEqual(self.enroll(RULES).returncode, 0)
        main = RULES.replace('signet', 'mainnet')
        self.assertEqual(self.enroll(main).returncode, 0)
        self.assertIn(main.encode(), command(['policy', 'show', SIGNER]).stdout)
        self.path.with_name('btc-regtest.rules').write_text(RULES.replace('signet', 'regtest'))
        for action in ['show', 'usage', 'explain']:
            result = command(['policy', action, SIGNER], FACTS.encode() if action == 'explain' else b'')
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertFalse(result.stdout)
            self.assertIn(b'btc-signet.rules', result.stderr)
            self.assertIn(b'btc-regtest.rules', result.stderr)
            self.assertIn(b'Remove one file', result.stderr)

    def test_shared_key(self):
        def transfer(units, chain=1):
            return b'0x02' + rlp.encode([chain, 1, 2, 3, 21000, eth.TO, units, b'', []]).hex().encode()

        asset = 'hype:testnet:spot:' + hype.ACTION['token'][7:]
        base = RULES.replace(SIGNER, ETH)
        ethereum = (base.replace('btc:signet', 'evm:1').replace('asset evm:1', 'asset evm:1:native')
                    .replace('5000', '63000').replace('200000', '163000'))
        spot = (base.replace('btc:signet', 'hype:testnet').replace('asset hype:testnet', 'asset ' + asset)
                .replace('5000', '0').replace('100000', '123456789').replace('200000', '123456789'))
        eth_digest = self.enroll(ethereum).stdout.strip()
        spot_digest = self.enroll(spot).stdout.strip()
        show = command(['policy', 'show', ETH]).stdout
        for rules, digest in [(ethereum, eth_digest), (spot, spot_digest)]:
            self.assertEqual(digest, hashlib.sha256(rules.encode()).hexdigest().encode())
            self.assertIn(rules.encode() + digest, show)
        action = json.dumps(hype.ACTION).encode()

        def approve(args, data, digest):
            review = command([args[0], 'review', *args[2:]], data)
            self.assertEqual(review.returncode, 0, review.stderr)
            self.assertIn(b'Spending policy SHA-256: ' + digest, review.stderr)
            sign = [*args, '--approve', review.stdout.strip().decode()]
            signed = command(sign, data)
            self.assertEqual(signed.returncode, 0, signed.stderr)
            self.assertTrue(signed.stdout)
            self.assertIn(b'Spending policy SHA-256: ' + digest, signed.stderr)
            return sign

        approve(eth.ETH_MAINNET, transfer(100000), eth_digest)
        spot_sign = approve(hype.SIGN, action, spot_digest)
        for args, data, reason in [
            (eth.ETH_MAINNET, transfer(100001), b'payment exceeds cap'),
            (hype.SIGN, json.dumps(dict(hype.ACTION, amount='1.23456790')).encode(), b'payment exceeds cap'),
            (eth.HYPEREVM_MAINNET, transfer(1, 999), b'no spending policy for evm:999'),
        ]:
            result = command([args[0], 'review', *args[2:]], data)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertFalse(result.stdout)
            self.assertIn(reason, result.stderr)
        self.assertEqual(self.enroll(ethereum.replace('100000', '99999'), '--replace').returncode, 0)
        self.assertIn(b'payment exceeds cap', command(['eth', 'review', *eth.ETH_MAINNET[2:]], transfer(100000)).stderr)
        replay = command(spot_sign, action)
        self.assertEqual(replay.returncode, 0, replay.stderr)
        self.assertIn(spot_digest, replay.stderr)
        self.assertCountEqual(command(['policy', 'usage', ETH]).stdout.splitlines(),
                              [b'evm:1:native used 163000 daily 163000', f'{asset} used 123456789 daily 123456789'.encode()])

    def test_migrate(self):
        self.assertEqual(self.enroll(RULES).returncode, 0)
        code = self.gate().stdout.strip().decode()
        self.assertEqual(self.gate(code).stdout, b'signed\n')
        log = self.home / 'usage' / f'{SIGNER}.log'
        history = log.read_bytes()
        legacy = self.home / 'policy' / f'{SIGNER}.rules'
        self.path.rename(legacy)
        self.path.parent.rmdir()
        self.refused(b'Legacy spending policy')
        self.assertIn(b'Legacy spending policy differs', self.enroll(RULES.replace('5000', '4999'), '--replace').stderr)
        self.assertEqual(self.enroll(RULES).returncode, 0)
        self.assertFalse(legacy.exists())
        self.assertEqual(self.path.read_text(), RULES)
        self.refused(b'daily limit exceeded', text='another')
        self.assertEqual(log.read_bytes(), history)
        legacy.write_text(RULES)
        self.refused(b'Legacy spending policy', code)
        self.assertEqual(self.enroll(RULES).returncode, 0)
        self.assertEqual(self.gate(code).stdout, b'signed\n')
        self.assertEqual(log.read_bytes(), history)

    def test_fee_budget(self):
        token = 'evm:1:erc20:' + '12' * 20
        header, block = RULES.split('asset ')
        rules = header.replace('btc:signet', 'evm:1') + 'asset ' + block.replace('btc:signet', token)
        facts = (FACTS.replace('network btc:signet', 'network evm:1').replace('asset btc:signet', 'asset ' + token)
                 .replace('100000', '1'))
        self.assertEqual(self.enroll(rules).returncode, 0)
        self.refused(b'no native budget for fees', facts=facts)
        explain = ['policy', 'explain', SIGNER]
        self.assertIn(b'no native budget for fees', command(explain, facts.encode()).stderr)
        free = facts.replace('5000', '0')
        code = self.gate(facts=free).stdout.decode().strip()
        self.assertEqual(self.gate(code, free).stdout, b'signed\n')

        rules += 'asset ' + block.replace('btc:signet', 'evm:1:native').replace('200000', '15000')
        self.assertEqual(self.enroll(rules, '--replace').returncode, 0)
        log = self.home / 'usage' / f'{SIGNER}.log'
        codes = [self.gate(facts=facts, text=str(i)).stdout.decode().strip() for i in range(4)]
        for i, code in enumerate(codes[:3]):
            self.assertEqual(self.gate(code, facts, str(i)).stdout, b'signed\n')
        full = log.read_bytes()
        self.assertEqual(self.gate(codes[0], facts, '0').stdout, b'signed\n')
        self.refused(b'daily limit exceeded', codes[3], facts, '3')
        self.refused(b'daily limit exceeded', facts=facts, text='3')
        preview = subprocess.run(['./sigmoid', *explain], input=facts.encode(), capture_output=True,
                                 start_new_session=True, timeout=10)
        self.assertEqual(preview.returncode, 1)
        self.assertFalse(preview.stdout)
        self.assertIn(facts.encode(), preview.stderr)
        self.assertIn(b'payment total 1\nfee cap 5000\nfee budget evm:1:native', preview.stderr)
        self.assertIn(f'{token} used 4 daily 200000\nevm:1:native used 15000 daily 15000'.encode(), preview.stderr)
        self.assertIn(b'rolling limit: refused\ndaily limit exceeded', preview.stderr)
        self.assertEqual(log.read_bytes(), full)
        self.assertEqual(command(['policy', 'usage', SIGNER]).stdout,
                         f'{token} used 4 daily 200000\nevm:1:native used 15000 daily 15000\n'.encode())
        self.assertEqual(self.enroll(rules.replace('evm:1', 'evm:10')).returncode, 0)
        other = facts.replace('evm:1', 'evm:10')
        code = self.gate(facts=other).stdout.decode().strip()
        self.assertEqual(self.gate(code, other).stdout, b'signed\n')
        self.refused(b'daily limit exceeded', facts=facts, text='3')
        usage = command(['policy', 'usage', SIGNER]).stdout
        self.assertIn(b'evm:1:native used 15000 daily 15000', usage)
        self.assertIn(b'evm:10:native used 5000 daily 15000', usage)

    def test_self_spend(self):
        self.assertEqual(self.enroll(RULES.replace('any', 'alice')).returncode, 0)
        facts = FACTS.split('recipient')[0]
        code = self.gate(facts=facts).stdout.decode().strip()
        self.assertEqual(self.gate(code, facts).stdout, b'signed\n')
        self.assertEqual(command(['policy', 'usage', SIGNER]).stdout, b'btc:signet used 5000 daily 200000\n')
        self.assertEqual(self.reserve(1, fee=9).returncode, 0)
        self.assertIn(b'conflicting', self.reserve(1, fee=8).stderr)
        self.assertIn(b'conflicting', self.reserve(2, fee=8).stderr)

    def test_gate_limits(self):
        digest = self.enroll(RULES.replace('any', 'alice')).stdout.decode().strip()
        for facts, reason in [(FACTS.replace('alice', 'bob'), b'recipient not allowed'),
                              (FACTS.replace('signet', 'mainnet'), b'no spending policy for btc:mainnet'),
                              (FACTS.replace('100000', '100001'), b'payment exceeds cap'),
                              (FACTS.replace('5000', '5001'), b'fee exceeds cap'),
                              (FACTS + f'recipient alice\namount {2**256 - 1}\n', b'payment total overflow')]:
            with self.subTest(reason=reason):
                self.refused(reason, facts=facts)
                frame = f'sigmoid-review-v1\nbtc:signet\n{SIGNER}\n{digest}\n{len(facts)}\n{facts}request'
                self.refused(reason, hashlib.sha256(frame.encode()).hexdigest(), facts)
        self.assertEqual((self.home / 'usage' / f'{SIGNER}.log').read_bytes(), b'')

    def test_gate_state(self):
        rules = (RULES.replace('currency -', 'currency USD').replace('fiat-payment -', 'fiat-payment 100000')
                 .replace('fiat-fee -', 'fiat-fee 5000'))
        self.assertEqual(self.enroll(rules).returncode, 0)
        quote = ('version 1\nasset btc:signet\ncurrency USD\nnumerator 1\ndenominator 1\n'
                 'valid-from 0\nvalid-until 4102444800\n')
        self.assertEqual(self.quote(quote).returncode, 0)
        code = self.gate().stdout.decode().strip()
        log = self.home / 'usage' / f'{SIGNER}.log'
        lock = Path(str(log) + '.lock')
        lock.touch()
        self.refused(b'usage lock', code)
        lock.unlink()
        self.assertEqual(self.quote(quote.replace('4102444800', '1')).returncode, 0)
        self.refused(b'payment quote expired\nfee quote expired', code)
        self.assertEqual(log.read_bytes(), b'')
        self.assertEqual(self.quote(quote).returncode, 0)
        log.write_text('corrupt')
        self.refused(b'invalid usage ledger', code)
        log.unlink()
        self.refused(b'missing', code)
        self.assertFalse(log.exists())

    def test_round_trip(self):
        text = (RULES.replace('currency -', 'currency USD').replace('fiat-payment -', 'fiat-payment 2100')
                .replace('fiat-fee -', 'fiat-fee 100').replace('approver -', 'approver ' + '12' * 32)
                .replace('second -', 'second 500').replace('any', 'alice,bob'))
        digest = hashlib.sha256(text.encode()).hexdigest().encode() + b'\n'
        result = self.enroll(text)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, digest)
        self.assertEqual(self.path.read_bytes(), text.encode())
        self.assertEqual(command(['policy', 'show', SIGNER]).stdout, text.encode() + digest)
        self.assertNotEqual(self.enroll(RULES).returncode, 0)
        self.assertEqual(self.path.read_bytes(), text.encode())

    def test_decimal_boundary(self):
        for value in ('01', str(2**256), '1' * 79, '1' * 257):
            with self.subTest(value=value):
                self.assertNotEqual(self.enroll(RULES.replace('5000', value), '--replace').returncode, 0)
        self.assertFalse(self.path.exists())
        text = RULES.replace('5000', str(2**256 - 1))
        result = self.enroll(text)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, hashlib.sha256(text.encode()).hexdigest().encode() + b'\n')
        self.assertEqual(self.path.read_bytes(), text.encode())

    def test_invalid(self):
        for old, new in [('fee 5000', 'fee 5000\nfee 1'), ('transfer', 'swap'),
                         ('second -', 'second -\n' + RULES[RULES.index('asset '):].strip().replace('100000', '1')),
                         ('5000', '-1'), ('5000', '0.5'),
                         ('version 1', 'version 0'), ('version 1', 'version 2'), ('fee ', 'fee  '),
                         ('fee ', 'tax '), ('\n', '\r\n'), ('any', 'bob,bob'), ('any', 'bob,alice'),
                         ('any', 'any,bob'), ('second -', 'second 5'), ('btc:signet', 'BTC'),
                         ('asset btc:signet', 'asset btc:mainnet'), (SIGNER, '../test')]:
            with self.subTest(new=new):
                self.assertNotEqual(self.enroll(RULES.replace(old, new), '--replace').returncode, 0)
        for bad in (RULES.rstrip(), RULES + '\n', RULES + '\0', RULES + 'x' * 16384):
            self.assertNotEqual(self.enroll(bad).returncode, 0)
        self.assertFalse(self.path.exists())
        self.assertIn(b'Invalid policy signer', command(['policy', 'show', '../test']).stderr)

    def test_explain(self):
        args = ['policy', 'explain', ETH]
        contract = '12' * 20
        rules = (RULES.replace(SIGNER, ETH).replace('btc:signet', 'evm:1')
                 .replace('asset evm:1', 'asset evm:1:erc20:' + contract).replace('any', 'alice,bob'))
        rules += 'asset evm:1:native\n' + RULES.split('asset btc:signet\n')[1]
        facts = f'''facts 1
network evm:1
signer {ETH}
action transfer
asset evm:1:erc20:{contract}
fee 50
recipient alice
amount 10
'''
        missing = command(args, facts.encode())
        self.assertEqual(missing.returncode, 1)
        self.assertIn(b'No spending policy enrolled', missing.stderr)
        self.assertEqual(self.enroll(rules).returncode, 0)
        for text in (facts.split('recipient')[0], facts, facts + 'recipient bob\namount 0\n'):
            result = command(args, text.encode())
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout, b'allowed\n')

        invalid = b'Invalid or non-canonical payment facts'
        for text, reason in [
            (facts.replace(contract, '34' * 20), b'unknown asset'),
            (facts + 'recipient change\namount 1\n', b'recipient not allowed at payment 2'),
            (facts.replace('evm:1', 'evm:10'), b'no spending policy for evm:10'),
            (facts.replace(ETH, 'other'), b'wrong signer'),
            (facts.replace('10\n', '010\n'), invalid),
            (facts.replace('50\n', str(2**256) + '\n'), invalid),
            (facts.rstrip(), invalid),
            (facts + '\n', invalid),
            (facts + '\0', invalid),
            (facts.replace('transfer', 'approve'), invalid),
            (facts.replace('transfer', 'create'), invalid),
            (facts.replace('transfer', 'call'), invalid),
        ]:
            with self.subTest(text=text):
                denied = command(args, text.encode())
                self.assertEqual(denied.returncode, 1, denied.stderr)
                self.assertIn(reason, denied.stderr)
                self.assertFalse(denied.stdout)

    def test_explain_full_width(self):
        maximum = str(2**256 - 1)
        self.assertEqual(self.enroll(RULES.replace('100000', maximum).replace('200000', maximum)).returncode, 0)
        facts = f'''facts 1
network btc:signet
signer {SIGNER}
action transfer
asset btc:signet
fee 0
recipient alice
amount {2**256 - 1}
'''
        result = command(['policy', 'explain', SIGNER], facts.encode())
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, b'allowed\n')

        overflow = facts + 'recipient bob\namount 1\n'
        self.assertIn(b'payment total overflow', command(['policy', 'explain', SIGNER], overflow.encode()).stderr)

    def reserve(self, amount, digit='a', asset='btc:signet', fee=0, points=()):
        return subprocess.run(['./usage-check', SIGNER, asset, str(amount), str(fee), digit * 64, *points],
                              capture_output=True, timeout=10)

    def test_usage(self):
        self.assertEqual(self.enroll(RULES).returncode, 0)
        log = self.home / 'usage' / f'{SIGNER}.log'
        args = ['policy', 'usage', SIGNER]
        self.assertEqual(command(args).stdout, b'btc:signet used 0 daily 200000\n')
        first = self.reserve(100000)
        self.assertEqual(first.returncode, 0, first.stderr)
        original = log.read_bytes()
        self.assertEqual(self.enroll(RULES.replace('5000', '5001'), '--replace').returncode, 0)
        self.assertEqual(self.reserve(100000).returncode, 0)
        self.assertIn(b'conflicting', self.reserve(99999).stderr)
        self.assertIn(b'daily limit exceeded', self.reserve(100001, 'b').stderr)
        self.assertEqual(log.read_bytes(), original)
        self.assertEqual(self.reserve(100000, 'b').returncode, 0)
        self.assertEqual(command(args).stdout, b'btc:signet used 200000 daily 200000\n')
        facts = (f'facts 1\nnetwork btc:signet\nsigner {SIGNER}\naction transfer\nasset btc:signet\n'
                 'fee 0\nrecipient alice\namount 100000\n').encode()
        explain = ['policy', 'explain', SIGNER]
        full = log.read_bytes()
        self.assertIn(b'daily limit exceeded', command(explain, facts).stderr)
        replay = subprocess.run(['./sigmoid', *explain, 'a' * 64], input=facts, capture_output=True,
                                start_new_session=True, timeout=10)
        self.assertEqual(replay.stdout, b'allowed\n', replay.stderr)
        self.assertIn(b'Cannot check self-approval', replay.stderr)
        self.assertIn(b'rolling limit: duplicate', replay.stderr)
        self.assertEqual(log.read_bytes(), full)
        log.write_text(f'{int(time.time()) - 86400} btc:signet 200000 0 {"a" * 64}\n')
        self.assertEqual(command(args).stdout, b'btc:signet used 0 daily 200000\n')
        self.assertEqual(self.reserve(200000, 'c').returncode, 0)

    def test_replacement_budget(self):
        self.assertEqual(self.enroll(RULES).returncode, 0)
        point = '01' * 32 + ':0'
        other = '01' * 32 + ':1'
        args = ['policy', 'usage', SIGNER]
        for code, fee in [('a', 300), ('b', 400), ('c', 200), ('d', 500)]:
            result = self.reserve(100000, code, fee=fee, points=[point])
            self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(command(args).stdout, b'btc:signet used 100500 daily 200000\n')
        self.assertIn(b'daily limit exceeded', self.reserve(99501, 'e', points=[other]).stderr)
        log = self.home / 'usage' / f'{SIGNER}.log'
        rows = log.read_text().splitlines()
        expired = int(time.time()) - 86400
        log.write_text(''.join(f'{expired} {row.split(" ", 1)[1]}\n' for row in rows[:-1]) + rows[-1] + '\n')
        self.assertEqual(command(args).stdout, b'btc:signet used 100500 daily 200000\n')
        self.assertEqual(self.reserve(99500, 'e', points=[other]).returncode, 0)
        self.assertEqual(command(args).stdout, b'btc:signet used 200000 daily 200000\n')

    def test_partial_overlap(self):
        self.assertEqual(self.enroll(RULES).returncode, 0)
        x, y = ('ab' * 32 + suffix for suffix in (':0', ':1'))
        for code, points in [('a', [x]), ('c', [x, y]), ('b', [y])]:
            result = self.reserve(100000, code, points=points)
            self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(b'daily limit exceeded', self.reserve(1, 'd').stderr)
        self.assertEqual(command(['policy', 'usage', SIGNER]).stdout, b'btc:signet used 200000 daily 200000\n')

    def test_invalid_outpoints(self):
        self.assertEqual(self.enroll(RULES).returncode, 0)
        log = self.home / 'usage' / f'{SIGNER}.log'
        x = 'ab' * 32 + ':0'
        for ps in ('', x + ',' + x, x + '1', x.upper(), x[:-1] + '4294967296', x[:-1] + '2,' + x):
            log.write_text(f'0 btc:signet 1 0 {"a" * 64} {ps}\n')
            self.assertIn(b'invalid usage ledger', self.reserve(1, 'b').stderr)

    def test_usage_assets(self):
        token = 'evm:1:erc20:' + '12' * 20
        native = 'evm:1:native'
        header, block = RULES.split('asset ')
        rules = header.replace('btc:signet', 'evm:1') + ''.join(
            'asset ' + block.replace('btc:signet', asset) for asset in (token, native))
        self.assertEqual(self.enroll(rules).returncode, 0)
        self.assertIn(b'invalid spent outpoints', self.reserve(1, 'a', token, points=['ab' * 32 + ':0']).stderr)
        self.assertEqual(self.reserve(200000, 'a', token).returncode, 0)
        self.assertIn(b'conflicting', self.reserve(200000, 'a', native).stderr)
        self.assertEqual(self.reserve(1, 'b', native).returncode, 0)
        self.assertEqual(command(['policy', 'usage', SIGNER]).stdout,
                         f'{token} used 200000 daily 200000\n{native} used 1 daily 200000\n'.encode())

    def test_usage_state(self):
        self.assertEqual(self.enroll(RULES).returncode, 0)
        log = self.home / 'usage' / f'{SIGNER}.log'
        lock = Path(str(log) + '.lock')
        lock.touch()
        self.assertIn(b'usage lock', self.reserve(1).stderr)
        self.assertTrue(lock.exists())
        lock.unlink()
        line = f'0 btc:signet 1 0 {"a" * 64}\n'
        for text in ('corrupt', line.rstrip(), '0' + line, line + line, '1' + line + line.replace('a' * 64, 'b' * 64),
                     line + '\0', line.replace(' 1 ', ' 01 '), line.replace('btc:signet', 'btc:bad')):
            log.write_text(text)
            self.assertIn(b'invalid usage ledger', self.reserve(1, 'b').stderr)
            self.assertEqual(log.read_text(), text)
        log.write_text(str(int(time.time()) + 3600) + line[1:])
        self.assertIn(b'clock earlier', self.reserve(1).stderr)
        self.assertIn(b'clock earlier', command(['policy', 'usage', SIGNER]).stderr)
        log.unlink()
        self.assertIn(b'missing', self.reserve(1).stderr)
        self.assertFalse(log.exists())

    def test_usage_race(self):
        self.assertEqual(self.enroll(RULES).returncode, 0)
        self.assertEqual(self.reserve(199999).returncode, 0)
        processes = [subprocess.Popen(['./usage-check', SIGNER, 'btc:signet', '1', '0', digit * 64],
                                      stderr=subprocess.PIPE) for digit in 'bc']
        errors = [p.communicate(timeout=10)[1] for p in processes]
        self.assertEqual(sorted(p.returncode for p in processes), [0, 1], errors)
        self.assertRegex(b''.join(errors), b'usage lock|daily limit exceeded')
        self.assertEqual(command(['policy', 'usage', SIGNER]).stdout, b'btc:signet used 200000 daily 200000\n')

    def test_usage_overflow(self):
        maximum = 2**256 - 1
        self.assertEqual(self.enroll(RULES.replace('200000', str(maximum))).returncode, 0)
        self.assertIn(b'daily total overflow', self.reserve(maximum, fee=1).stderr)
        self.assertEqual(self.reserve(maximum).returncode, 0)
        self.assertIn(b'daily total overflow', self.reserve(1, 'b').stderr)

    def test_native_caps(self):
        self.assertEqual(self.enroll(RULES).returncode, 0)
        facts = (f'facts 1\nnetwork btc:signet\nsigner {SIGNER}\naction transfer\nasset btc:signet\n'
                 'fee 5000\nrecipient alice\namount 80000\nrecipient bob\namount 20000\n')
        args = ['policy', 'explain', SIGNER]
        self.assertEqual(command(args, facts.encode()).stdout, b'allowed\n')
        for old, new, reason in [('20000', '20001', b'payment exceeds cap'),
                                 ('5000', '5001', b'fee exceeds cap'),
                                 ('fee 5000', 'estimate 1', b'Invalid or non-canonical payment facts')]:
            result = command(args, facts.replace(old, new).encode())
            self.assertEqual(result.returncode, 1)
            self.assertIn(reason, result.stderr)

    def quote(self, text):
        self.source.write_bytes(text.encode())
        return command(['policy', 'quote', str(self.source)])

    def test_fiat_caps(self):
        asset = 'evm:1:erc20:' + '12' * 20
        rules = (RULES.replace('network btc:signet', 'network evm:1').replace('asset btc:signet', 'asset ' + asset)
                 .replace('currency -', 'currency USD').replace('fiat-payment -', 'fiat-payment 2')
                 .replace('fiat-fee -', 'fiat-fee 3'))
        rules += 'asset evm:1:native\n' + RULES.split('asset btc:signet\n')[1]
        self.assertEqual(self.enroll(rules).returncode, 0)
        facts = (f'facts 1\nnetwork evm:1\nsigner {SIGNER}\naction transfer\nasset {asset}\n'
                 'fee 9\nrecipient alice\namount 4\n')
        args = ['policy', 'explain', SIGNER]
        quote = (f'version 1\nasset {asset}\ncurrency USD\nnumerator 1\ndenominator 2\n'
                 'valid-from 0\nvalid-until 4102444800\n')
        native = quote.replace(asset, 'evm:1:native').replace('denominator 2', 'denominator 3')
        self.assertIn(b'missing payment quote', command(args, facts.encode()).stderr)
        self.assertEqual(self.quote(quote).returncode, 0)
        self.assertIn(b'missing fee quote', command(args, facts.encode()).stderr)
        self.assertEqual(self.quote(native).returncode, 0)
        self.assertEqual(command(args, facts.encode()).stdout, b'allowed\n')
        for old, new, reason in [('amount 4', 'amount 5', b'payment exceeds fiat cap'),
                                 ('fee 9', 'fee 10', b'fee exceeds fiat cap')]:
            result = command(args, facts.replace(old, new).encode())
            self.assertEqual(result.returncode, 1)
            self.assertIn(reason, result.stderr)
        for old, new, reason in [('4102444800', '1', b'payment quote expired'),
                                 ('from 0', 'from 4102444799', b'payment quote not yet valid'),
                                 ('USD', 'EUR', b'payment quote has wrong currency'),
                                 ('numerator 1', f'numerator {2**255}', b'payment valuation overflow')]:
            self.assertEqual(self.quote(quote.replace(old, new)).returncode, 0)
            result = command(args, facts.encode())
            self.assertEqual(result.returncode, 1)
            self.assertIn(reason, result.stderr)
        path = self.home / 'quotes' / (hashlib.sha256(asset.encode()).hexdigest() + '.quote')
        path.write_text(quote.replace('evm:1:', 'evm:10:'))
        self.assertIn(b'payment quote has wrong asset', command(args, facts.encode()).stderr)
        path.write_text('corrupt')
        self.assertIn(b'Invalid or non-canonical quote', command(args, facts.encode()).stderr)
        self.assertEqual(self.enroll(rules.replace('USD', '-').replace('payment 2\n', 'payment -\n')
                                     .replace('fee 3\n', 'fee -\n'), '--replace').returncode, 0)
        self.assertEqual(command(args, facts.encode()).stdout, b'allowed\n')

    def test_shared_quote_product_boundary(self):
        maximum = 2**256 - 1
        rules = (RULES.replace('currency -', 'currency USD').replace('fiat-payment -', f'fiat-payment {maximum}')
                 .replace('fiat-fee -', 'fiat-fee 0').replace('payment 100000', f'payment {maximum}')
                 .replace('daily 200000', f'daily {maximum}'))
        self.assertEqual(self.enroll(rules).returncode, 0)
        facts = (f'facts 1\nnetwork btc:signet\nsigner {SIGNER}\naction transfer\nasset btc:signet\n'
                 f'fee 0\nrecipient alice\namount {maximum}\n')
        args = ['policy', 'explain', SIGNER]
        for price in (1, 2):
            quote = (f'version 1\nasset btc:signet\ncurrency USD\nnumerator {price}\ndenominator {price}\n'
                     'valid-from 0\nvalid-until 4102444800\n')
            self.assertEqual(self.quote(quote).returncode, 0)
            result = command(args, facts.encode())
            if price == 1:
                self.assertEqual(result.stdout, b'allowed\n', result.stderr)
            else:
                self.assertEqual(result.returncode, 1)
                self.assertIn(b'payment valuation overflow', result.stderr)

    def test_invalid_quotes(self):
        quote = ('version 1\nasset btc:signet\ncurrency USD\nnumerator 1\ndenominator 2\n'
                 'valid-from 1\nvalid-until 2\n')
        for old, new in [('version 1', 'version 2'), ('btc:signet', '../btc'), ('USD', 'usd'), ('USD', 'US'),
                         ('numerator 1', 'numerator 0'), ('denominator 2', 'denominator 0'),
                         ('numerator 1', f'numerator {2**256}'), ('denominator 2', 'denominator 02'),
                         ('from 1', 'from 3'), ('until 2', f'until {2**48}'), ('until 2\n', 'until 2'),
                         ('until 2', 'until 2\ncurrency USD'), ('\n', '\r\n')]:
            with self.subTest(new=new):
                self.assertNotEqual(self.quote(quote.replace(old, new)).returncode, 0)
        self.assertFalse((self.home / 'quotes').exists())

    def test_second_approval(self):
        phrase = 'legal winner thank year wave sausage worth useful legal winner thank yellow'
        key = bip32.HDKey.from_seed(bip39.mnemonic_to_seed(phrase)).derive('m/165h/0h').key
        pub = command(['policy', 'approver'], phrase=phrase)
        self.assertEqual(pub.returncode, 0, pub.stderr)
        self.assertEqual(pub.stdout, key.xonly().hex().encode() + b'\n')
        self.assertNotEqual(command(['policy', 'approver']).stdout, pub.stdout)
        rules = RULES.replace('approver -', 'approver ' + pub.stdout.decode().strip()).replace('second -', 'second 10')
        self.assertEqual(self.enroll(rules).returncode, 0)
        args = ['policy', 'explain', SIGNER]
        facts = f'''facts 1
network btc:signet
signer {SIGNER}
action transfer
asset btc:signet
fee 0
recipient alice
amount 6
recipient bob
amount '''
        for amount in ('3', '4'):
            self.assertEqual(command(args, (facts + amount + '\n').encode()).stdout, b'allowed\n')
        over = (facts + '5\n').encode()
        review = self.gate(facts=over.decode())
        self.assertIn(b'second approval required', review.stderr)
        code = review.stdout.decode().strip()
        self.refused(b'second approval required', code, over.decode())
        log = self.home / 'usage' / f'{SIGNER}.log'
        self.assertEqual(log.read_bytes(), b'')
        self.assertIn(b'second approval required', command(args, over).stderr)
        self.assertIn(b'second approval required', command([*args, code], over).stderr)
        self.assertNotEqual(command([*args, '../bad'], over).returncode, 0)
        expiry = str(int(time.time()) + 3600)
        attest = ['policy', 'attest', code, expiry]
        signed = command(attest, phrase=phrase)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        signature = signed.stdout.splitlines()[3]
        digest = hashlib.sha256(f'sigmoid-attest-v1\n{code}\n{expiry}'.encode()).digest()
        self.assertTrue(key.get_public_key().schnorr_verify(ec.SchnorrSig.parse(bytes.fromhex(signature.decode())), digest))
        path = self.home / 'approvals' / f'{code}.attest'
        path.parent.mkdir()
        path.write_bytes(signed.stdout)
        self.refused(b'self-approval refused', code, over.decode(), own=pub.stdout.decode().strip())
        self.assertEqual(log.read_bytes(), b'')
        self.assertEqual(self.gate(code, over.decode()).stdout, b'signed\n')
        allowed = command([*args, code], over)
        self.assertEqual(allowed.returncode, 0, allowed.stderr)
        self.assertEqual(allowed.stdout, b'allowed\n')
        self.assertIn(b'Cannot check self-approval', allowed.stderr)
        other = 'ab' * 32
        old = command(['policy', 'attest', other, expiry], phrase=phrase)
        wrong = command(attest)
        self.assertEqual(old.returncode, 0, old.stderr)
        self.assertEqual(wrong.returncode, 0, wrong.stderr)
        for end in ('1', str(int(time.time()) + 8 * 86400)):
            self.assertNotEqual(command(['policy', 'attest', code, end], phrase=phrase).returncode, 0)
            msg = hashlib.sha256(f'sigmoid-attest-v1\n{code}\n{end}'.encode()).digest()
            sig = key.schnorr_sign(msg).serialize().hex()
            path.write_text(f'attestation 1\n{code}\n{end}\n{sig}\n')
            self.assertIn(b'expired or more than seven days ahead', command([*args, code], over).stderr)
        for text, reason in [
            (old.stdout, b'code mismatch'),
            (old.stdout.replace(other.encode(), code.encode()), b'invalid second approval signature'),
            (wrong.stdout, b'invalid second approval signature'),
            (signed.stdout.replace(expiry.encode(), str(int(expiry) + 1).encode()), b'invalid second approval signature'),
            (signed.stdout.replace(signature, b'00' * 64), b'invalid second approval signature'),
            (signed.stdout + b'\n', b'second approval required'),
            (signed.stdout.replace(b'attestation 1', b'attestation 2'), b'second approval required'),
            (signed.stdout.replace(expiry.encode(), b'0' + expiry.encode()), b'second approval required'),
        ]:
            with self.subTest(reason=reason, text=text):
                path.write_bytes(text)
                self.refused(reason, code, over.decode())
                result = command([*args, code], over)
                self.assertEqual(result.returncode, 1)
                self.assertIn(reason, result.stderr)
                self.assertFalse(result.stdout)

    def test_missing_facts(self):
        original = command(REVIEW, DATA)
        self.assertIn(b'No spending policy enrolled', original.stderr)
        sign = [*SIGN, '--approve', original.stdout.strip().decode()]
        self.assertEqual(command(sign, DATA).returncode, 0)
        for text in (RULES, RULES.replace('signet', 'mainnet')):
            self.assertEqual(self.enroll(text).returncode, 0)
            for args in (REVIEW, sign):
                refused = command(args, DATA)
                self.assertEqual(refused.returncode, 1)
                self.assertIn(b'cannot enforce', refused.stderr)
                self.assertFalse(refused.stdout)

    def test_corrupt_state_never_means_unenrolled(self):
        self.path.parent.mkdir(parents=True)
        self.refused(b'no spending policy for btc:signet')
        for text in ('', RULES.replace(SIGNER, 'other'), RULES.replace('signet', 'mainnet'), RULES + ' ' * 16384):
            self.path.write_text(text)
            self.assertEqual(self.gate().returncode, 1)
        self.path.unlink()
        self.path.symlink_to(self.home / 'missing')
        self.assertNotEqual(self.gate().returncode, 0)
        self.path.unlink()
        self.path.mkdir()
        self.assertNotEqual(self.gate().returncode, 0)
