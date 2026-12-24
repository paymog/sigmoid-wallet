import hashlib
import os
import sqlite3
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

from embit import bech32, bip32, bip39, descriptor, ec, networks, psbt, script
from embit.descriptor.checksum import add_checksum
from embit import transaction as tx

import subprocess

from check import BINARY, PHRASE, command, invoke

ACCOUNTS = tempfile.TemporaryDirectory(prefix='sigmoid-accounts.')


def foreign_account(net):
    from multisig_check import pair
    strangers = [bip32.HDKey.from_seed(bytes([seed]) * 32) for seed in (7, 8, 9)]
    return pair([f"[{root.my_fingerprint.hex()}/48'/1'/0'/2']{root.derive('m/48h/1h/0h/2h').to_public().to_base58(net['xpub'])}" for root in strangers])[0]


def account(text):
    path = os.path.join(ACCOUNTS.name, hashlib.sha256(text.encode()).hexdigest())
    with open(path, 'w') as file:
        file.write(text + '\n')
    return path


MAIN = ['--network', 'mainnet']
SIGN = ['btc', 'sign', *MAIN]
REVIEW = ['btc', 'review', *MAIN]
NETWORK = networks.NETWORKS['main']
ROOT = bip32.HDKey.from_seed(bip39.mnemonic_to_seed(PHRASE))


def fixture(coin=0):
    # Synthetic outpoints only. The second funding transaction has a witness.
    paths = [bip32.parse_path(f'm/{purpose}h/{coin}h/0h/0/0') for purpose in (84, 86)]
    keys = [ROOT.derive(path).get_public_key() for path in paths]
    scripts = [script.p2wpkh(keys[0]), script.p2tr(keys[1])]
    parents = [
        tx.Transaction(vin=[tx.TransactionInput(b'\x03' * 32, 0)],
                       vout=[tx.TransactionOutput(100_000, scripts[0])]),
        tx.Transaction(vin=[tx.TransactionInput(b'\x04' * 32, 1, witness=tx.Witness([b'fixture']))],
                       vout=[tx.TransactionOutput(200_000, scripts[1])]),
    ]
    dest = script.p2wpkh(bip32.HDKey.from_seed(bytes(32)).get_public_key())
    change_path = bip32.parse_path(f'm/84h/{coin}h/0h/1/3')
    change_key = ROOT.derive(change_path).get_public_key()
    request = psbt.PSBT(tx.Transaction(
        vin=[tx.TransactionInput(parent.txid(), 0) for parent in parents],
        vout=[tx.TransactionOutput(99_700, dest), tx.TransactionOutput(200_000, script.p2wpkh(change_key))],
    ))
    for scope, parent in zip(request.inputs, parents):
        scope.non_witness_utxo = parent
        scope.witness_utxo = tx.TransactionOutput.parse(parent.vout[0].serialize())
    request.inputs[0].bip32_derivations[keys[0]] = psbt.DerivationPath(ROOT.my_fingerprint, paths[0])
    request.inputs[1].taproot_bip32_derivations[keys[1]] = ([], psbt.DerivationPath(ROOT.my_fingerprint, paths[1]))
    request.inputs[1].taproot_internal_key = keys[1]
    # The recipient falsely claims the same wallet change origin as the actual change.
    for scope in request.outputs:
        scope.bip32_derivations[change_key] = psbt.DerivationPath(ROOT.my_fingerprint, change_path)
    return request, keys


def multisig_plan(tmp, roots, accounts=(0, 0, 0)):
    # A regtest 2-of-3 profile with one synthetic coin at receive index 4.
    from multisig_check import pair
    from test_wallet import wallet
    net = networks.NETWORKS['regtest']
    keys = []
    for root, number in zip(roots, accounts, strict=True):
        xpub = root.derive(f'm/48h/1h/{number}h/2h').to_public().to_base58(net['xpub'])
        keys.append(f"[{root.my_fingerprint.hex()}/48'/1'/{number}'/2']{xpub}")
    receive, change = pair(keys)
    external = descriptor.Descriptor.from_string(receive)
    dest = script.p2wpkh(bip32.HDKey.from_seed(bytes(32)).get_public_key())
    parent = tx.Transaction(vin=[tx.TransactionInput(b'\x05' * 32, 0)],
                            vout=[tx.TransactionOutput(100_000, external.derive(4).script_pubkey())])
    record = f'{parent.txid().hex()}:0:{parent.serialize().hex()}:-:-:-:0:4'
    db = os.path.join(tmp, 'public.db')
    assert wallet('--db', db, 'list').returncode == 0
    with sqlite3.connect(db) as conn:
        conn.execute("INSERT INTO profiles VALUES('multi','btc','regtest',?,?)", (external.derive(0).address(net), "m/48'/1'/0'/2'/0/0"))
        conn.execute('CREATE TABLE descriptors(name TEXT PRIMARY KEY NOT NULL, receive TEXT NOT NULL, change TEXT NOT NULL)')
        conn.execute("INSERT INTO descriptors VALUES('multi',?,?)", (receive, change))

    def build(cap, *records):
        return wallet('build', db, 'multi', 'regtest', '2', cap, dest.address(net), '0.0005', '--inputs', *records)
    return keys, parent, dest, record, build


class BitcoinPolicy(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name)
        env = patch.dict(os.environ, SIGMOID_HOME=str(self.home))
        env.start()
        self.addCleanup(env.stop)
        self.request, _ = fixture()
        self.request.inputs[0].sequence = 0xfffffffd
        self.dest = self.request.outputs[0].script_pubkey.address(NETWORK)

    def enroll(self, recipient=None, network='mainnet', payment=99700, fee=500, daily=150000,
               approver='-', second='-'):
        rules = self.home / 'input'
        rules.write_text(f'''version 1
network btc:{network}
signer {ROOT.sec().hex()}
fee {fee}
currency -
fiat-payment -
fiat-fee -
approver {approver}
asset btc:{network}
action transfer
recipients {recipient or self.dest}
payment {payment}
daily {daily}
second {second}
''')
        result = command(['policy', 'enroll', str(rules), '--replace'])
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.decode().strip()

    def refused(self, result, reason):
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn(reason, result.stderr)
        self.assertFalse(result.stdout)

    def review(self, data, args=SIGN):
        result = command(['btc', 'review', *args[2:]], data)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertRegex(result.stdout, rb'^[0-9a-f]{64}\n$')
        return result.stdout.decode().strip()

    def assert_usage(self, amount):
        result = command(['policy', 'usage', ROOT.sec().hex()])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(f'btc:mainnet used {amount} daily '.encode(), result.stdout)

    def test_change_only_fee(self):
        self.enroll(payment=0, fee=301, daily=600)
        self.request.outputs.pop(0)
        change = self.request.outputs[0]
        change.value = 299_698
        self.refused(command(REVIEW, self.request.to_base64().encode()), b'fee exceeds cap')
        change.value = 299_699
        later = self.request.to_base64().encode()
        later_code = self.review(later)
        change.value = 299_700
        data = self.request.to_base64().encode()
        code = self.review(data)
        self.assert_usage(0)
        result = command([*SIGN, '--approve', code], data)
        self.assertEqual(result.returncode, 0, result.stderr)
        reply = psbt.PSBT.from_base64(result.stdout.decode().strip())
        self.assertTrue(reply.inputs[0].partial_sigs)
        self.assertIn(b'\x13', reply.inputs[1].unknown)
        self.assert_usage(300)
        bumped = command([*SIGN, '--approve', later_code], later)
        self.assertEqual(bumped.returncode, 0, bumped.stderr)
        self.assert_usage(301)

    def test_mixed_and_replacement(self):
        data = self.request.to_base64().encode()
        original = invoke(SIGN, data)
        self.assertEqual(original.returncode, 0, original.stderr)
        self.enroll()
        previous = self.review(data)
        self.enroll(fee=400, daily=100100)
        self.refused(command([*SIGN, '--approve', previous], data), b'Approval mismatch')
        code = self.review(data)
        self.request.outputs[1].value -= 100
        replacement = self.request.to_base64().encode()
        next_code = self.review(replacement)
        self.assertNotEqual(code, next_code)
        signed = command([*SIGN, '--approve', code], data)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        self.assertEqual(signed.stdout, original.stdout)
        self.assert_usage(100000)
        approved = command([*SIGN, '--approve', next_code], replacement)
        self.assertEqual(approved.returncode, 0, approved.stderr)
        self.assert_usage(100100)
        log = self.home / 'usage' / f'{ROOT.sec().hex()}.log'
        first, second = log.read_text().splitlines()
        points = ','.join(sorted(f'{i.txid.hex()}:{i.vout}' for i in self.request.inputs))
        self.assertEqual(first.split()[4:], [code, points])
        self.assertEqual(second.split()[4:], [next_code, points])
        log.write_text(f'{int(time.time()) - 86400} {first.split(" ", 1)[1]}\n{second}\n')
        self.assert_usage(100100)

    def approve(self, request):
        data = request.to_base64().encode()
        result = command([*SIGN, '--approve', self.review(data)], data)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_partial_overlap(self):
        self.enroll(daily=200000)
        left, _ = fixture()
        left.inputs.pop()
        left.outputs.pop()
        right, _ = fixture()
        right.inputs.pop(0)
        right.outputs[1].value = 100000
        for request, used in [(left, 100000), (self.request, 100000), (right, 200000)]:
            self.approve(request)
            self.assert_usage(used)

    def test_child_pays_for_parent(self):
        self.enroll(daily=200000)
        self.approve(self.request)
        parent = self.request.tx
        child = psbt.PSBT(tx.Transaction(vin=[tx.TransactionInput(parent.txid(), 1)],
                                         vout=[parent.vout[0], tx.TransactionOutput(100000, parent.vout[1].script_pubkey)]))
        child.inputs[0].non_witness_utxo = parent
        child.inputs[0].bip32_derivations = self.request.outputs[1].bip32_derivations
        child.outputs[1].bip32_derivations = self.request.outputs[1].bip32_derivations
        self.approve(child)
        self.assert_usage(200000)

    def test_limits_and_false_change(self):
        data = self.request.to_base64().encode()
        for rules, reason in [
            (dict(payment=99699), b'payment exceeds cap'),
            (dict(fee=299), b'fee exceeds cap'),
            (dict(recipient=self.request.outputs[1].script_pubkey.address(NETWORK)), b'recipient not allowed'),
        ]:
            self.enroll(**rules)
            self.refused(command(REVIEW, data), reason)
        self.enroll()
        self.request.outputs[1].value -= 1000
        stranger = script.p2tr(ROOT.derive('m/86h/0h/0h/0/5').get_public_key())
        self.request.outputs.append(psbt.OutputScope(vout=tx.TransactionOutput(1000, stranger)))
        extra = self.request.to_base64().encode()
        self.refused(command(REVIEW, extra), b'recipient not allowed at payment 2')
        self.enroll(recipient='any')
        self.refused(command(REVIEW, extra), b'payment exceeds cap')

    def test_taproot_change_and_canonical_recipient(self):
        self.enroll()
        change = self.request.outputs[1]
        path = bip32.parse_path('m/86h/0h/0h/1/5')
        key = ROOT.derive(path).get_public_key()
        change.bip32_derivations.clear()
        change.script_pubkey = script.p2tr(key)
        change.taproot_bip32_derivations[key] = ([], psbt.DerivationPath(ROOT.my_fingerprint, path))
        for address in (self.dest, self.dest.upper()):
            version, program = bech32.decode('bc', address)
            self.request.outputs[0].script_pubkey = script.Script(bytes([version, len(program), *program]))
            result = command(REVIEW, self.request.to_base64().encode())
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(f'{self.dest}  99700 sat'.encode(), result.stderr)
            self.assertIn(b'Spending policy: allowed', result.stderr)
        change.script_pubkey = script.p2tr(ROOT.derive('m/86h/0h/0h/0/5').get_public_key())
        self.refused(command(REVIEW, self.request.to_base64().encode()), b'recipient not allowed at payment 2')

    def test_unverified_taproot_amount(self):
        request, _ = fixture(1)
        request.inputs[1].non_witness_utxo = None
        data = request.to_base64().encode()
        args = ['btc', 'sign', '--network', 'signet']
        self.assertEqual(invoke(args, data).returncode, 0)
        code = self.review(data, args)
        self.enroll(recipient='any', network='signet')
        self.refused(command(['btc', 'review', *args[2:]], data), b'cannot enforce')
        self.refused(command([*args, '--approve', code], data), b'cannot enforce')

    def test_second_approval(self):
        phrase = 'legal winner thank year wave sausage worth useful legal winner thank yellow'
        approver = command(['policy', 'approver'], phrase=phrase)
        self.assertEqual(approver.returncode, 0, approver.stderr)
        self.enroll(approver=approver.stdout.decode().strip(), second=99699)
        data = self.request.to_base64().encode()
        code = self.review(data)
        args = [*SIGN, '--approve', code]
        self.refused(command(args, data), b'second approval required')
        proof = command(['policy', 'attest', code, str(int(time.time()) + 3600)], phrase=phrase)
        self.assertEqual(proof.returncode, 0, proof.stderr)
        path = self.home / 'approvals' / f'{code}.attest'
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(proof.stdout)
        result = command(args, data)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(psbt.PSBT.from_base64(result.stdout.decode().strip()).inputs[0].partial_sigs)

    def test_multisig_partial(self):
        from multisig_check import pair
        roots = [ROOT, bip32.HDKey.from_seed(b'\x02' * 32), bip32.HDKey.from_seed(b'\x03' * 32)]
        keys, _, dest, record, build = multisig_plan(self.home, roots)
        desc = pair(keys)[0]
        args = ['btc', 'sign', '--network', 'regtest', '--account', account(desc)]
        request = psbt.PSBT.from_base64(build('380', record).stdout.decode().strip())
        self.assertEqual(request.sign_with(roots[1]), 1)
        data = request.to_base64().encode()
        original = invoke(args, data)
        self.assertEqual(original.returncode, 0, original.stderr)
        address = dest.address(networks.NETWORKS['regtest'])
        digest = self.enroll(address, 'regtest', payment=49999)
        self.refused(command(['btc', 'review', *args[2:]], data), b'payment exceeds cap')
        # Even a matching code computed outside review must not release a partial signature.
        signer = ROOT.sec().hex()
        facts = (f'facts 1\nnetwork btc:regtest\nsigner {signer}\naction transfer\nasset btc:regtest\n'
                 f'fee 380\nrecipient {address}\namount 50000\n')
        frame = f'sigmoid-review-v1\nbtc:regtest:{desc}\n{signer}\n{digest}\n{len(facts)}\n{facts}'
        denied = hashlib.sha256(frame.encode() + data).hexdigest()
        self.refused(command([*args, '--approve', denied], data), b'payment exceeds cap')
        self.enroll(address, 'regtest', payment=50000)
        result = command([*args, '--approve', self.review(data, args)], data)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, original.stdout)
        reply = psbt.PSBT.from_base64(result.stdout.decode().strip())
        self.assertEqual(len(reply.inputs[0].partial_sigs), 2)
        log = self.home / 'usage' / f'{signer}.log'
        self.assertEqual(log.read_text().split()[5], f'{request.inputs[0].txid.hex()}:0')


class BitcoinMainnet(unittest.TestCase):
    def test_recover_addresses_and_descriptors(self):
        password = 'disposable test passphrase'
        recovered = bip32.HDKey.from_seed(bip39.mnemonic_to_seed(PHRASE, password))
        for purpose, wrapper, encode in [(84, 'wpkh', script.p2wpkh), (86, 'tr', script.p2tr)]:
            with self.subTest(purpose=purpose):
                path = f"m/{purpose}'/0'/0'"
                exported = command(['btc', 'xpub', *MAIN, '--path', path], passphrase=password)
                address = command(['btc', 'address', *MAIN, '--path', path + '/0/7'], passphrase=password)
                self.assertEqual(exported.returncode, 0, exported.stderr)
                self.assertEqual(address.returncode, 0, address.stderr)
                xpub, receive, change = exported.stdout.decode().splitlines()
                self.assertEqual(xpub, recovered.derive(path).to_public().to_base58())
                for branch, desc in enumerate((receive, change)):
                    self.assertEqual(desc, add_checksum(f'{wrapper}([{recovered.my_fingerprint.hex()}{path[1:]}]{xpub}/{branch}/*)'))
                    for index in (0, 7, 30):
                        expected = encode(recovered.derive(f'{path}/{branch}/{index}').get_public_key()).address(NETWORK)
                        self.assertEqual(descriptor.Descriptor.from_string(desc).derive(index).address(NETWORK), expected)
                        if (branch, index) == (0, 7):
                            self.assertEqual(address.stdout.decode().strip(), expected)

    def test_reject_bad_pairs_before_rpc(self):
        from test_wallet import wallet
        root = bip32.HDKey.from_seed(bip39.mnemonic_to_seed(PHRASE))
        account = root.derive("m/84'/0'/0'")
        public = account.to_public().to_base58()
        def desc(branch, key=public, coin=0, fp='12345678'):
            return add_checksum(f"wpkh([{fp}/84'/{coin}'/0']{key}/{branch}/*)")
        for receive, change in [(desc(0), desc(1, fp='87654321')),
                                (desc(0), desc(1)[:-1] + '!'),
                                (desc(0, coin=1), desc(1, coin=1)),
                                (desc(0, account.to_base58()), desc(1, account.to_base58())),
                                (desc(1), desc(0))]:
            shown = script.p2wpkh(account.derive([0, 0]).get_public_key()).address(NETWORK)
            for command_line in (['import-btc'], ['import-hardware']):
                extra = [shown] if command_line == ['import-hardware'] else []
                result = wallet('--db', ':memory:', *command_line, 'test', '--network', 'mainnet',
                                '--port', '0', '--cookie', 'missing', receive, change, *extra)
                self.assertEqual(result.returncode, 1)
                self.assertNotIn(b'RPC port', result.stderr)
                self.assertNotIn(account.to_base58().encode(), result.stderr)

    def test_reject_bad_multisig_before_rpc(self):
        from multisig_check import cosigners, pair
        from test_wallet import wallet
        keys = cosigners(0, NETWORK['xpub'])
        extra = [f"[{bip32.HDKey.from_seed(bytes([seed]) * 32).my_fingerprint.hex()}/48'/0'/0'/2']"
                 f"{bip32.HDKey.from_seed(bytes([seed]) * 32).derive('m/48h/0h/0h/2h').to_public().to_base58()}" for seed in range(4, 17)]
        secret = bip32.HDKey.from_seed(bytes([1]) * 32).derive('m/48h/0h/0h/2h')
        legacy = bip32.HDKey.from_seed(bytes([1]) * 32).derive('m/84h/0h/0h').to_public().to_base58()
        origin = keys[0].split(']')[0]

        def run(receive, change):
            return wallet('--db', ':memory:', 'import-multisig', 'test', '--network', 'mainnet',
                          '--port', '0', '--cookie', 'missing', receive, change)
        valid = run(*pair(keys))
        self.assertEqual(valid.returncode, 1)
        self.assertIn(b'RPC port', valid.stderr)
        self.assertIn(b'RPC port', run(*pair(keys + extra[:12], 15)).stderr)
        receive, change = pair(keys)
        for bad in [pair([keys[0], keys[0], keys[1]]), pair(keys, 0), pair(keys, 4), pair(keys[:1], 1),
                    pair(keys + extra, 2), (receive, pair(keys[::-1])[1]), (receive, receive), (change, receive),
                    (receive, change[:-1] + '!'), (receive.replace('sortedmulti', 'multi'), change.replace('sortedmulti', 'multi')),
                    pair([f'{origin}]{secret.to_base58()}', *keys[1:]]),
                    pair(cosigners(1, networks.NETWORKS['test']['xpub'])),
                    pair(cosigners(1, NETWORK['xpub'])),
                    pair([f"{origin.split('/')[0]}/84'/0'/0']{legacy}", *keys[1:]])]:
            result = run(*bad)
            self.assertEqual(result.returncode, 1, bad)
            self.assertNotIn(b'RPC port', result.stderr, bad)
            self.assertNotIn(secret.to_base58().encode(), result.stderr)

    def test_cosign_multisig(self):
        from embit.finalizer import finalize_psbt
        from multisig_check import pair
        net = networks.NETWORKS['regtest']
        roots = [ROOT, bip32.HDKey.from_seed(b'\x02' * 32), bip32.HDKey.from_seed(b'\x03' * 32)]
        with tempfile.TemporaryDirectory() as tmp:
            keys, parent, dest, record, build = multisig_plan(tmp, roots)
            unsigned = build('380', record).stdout
        receive, change = pair(keys)
        internal = descriptor.Descriptor.from_string(change)
        args = ['btc', 'sign', '--network', 'regtest', '--account', account(receive)]
        mine = ROOT.derive('m/48h/1h/0h/2h/0/4').get_public_key()

        def fresh():
            return psbt.PSBT.from_base64(unsigned.decode().strip())
        result = invoke(args, unsigned)
        self.assertEqual(result.returncode, 0, result.stderr)
        shown = result.stderr.decode()
        self.assertIn('Multisig: 2 of 3 signatures. Cosigners: ' + ' '.join(root.my_fingerprint.hex() for root in roots), shown)
        mark = descriptor.Descriptor.from_string(receive).derive(0).address(net)
        self.assertIn('Account fingerprint (first receive address): ' + mark, shown)
        enroll = ['btc', 'enroll', '--network', 'regtest', '--account']
        for text, same in [(receive, True), (pair(keys[::-1])[0], True), (pair(keys, 3)[0], False)]:
            enrolled = command([*enroll, account(text)], b'')
            self.assertEqual(enrolled.returncode, 0, enrolled.stderr)
            self.assertEqual(enrolled.stdout.decode().strip() == mark, same)
        self.assertNotEqual(command([*enroll, os.path.join(ACCOUNTS.name, 'unknown')], b'').returncode, 0)
        self.assertIn(b'not a cosigner', command([*enroll, account(foreign_account(net))], b'').stderr)
        self.assertIn(dest.address(net), shown)
        self.assertIn(internal.derive(0).address(net), shown)
        self.assertIn('Output 2 is change of this multisig account', shown)
        self.assertIn('380 sat', shown)
        reply = psbt.PSBT.from_base64(result.stdout.decode().strip())
        scope = reply.inputs[0]
        self.assertEqual(list(scope.partial_sigs), [mine])
        signature = scope.partial_sigs[mine]
        digest = reply.tx.sighash_segwit(0, scope.witness_script, 100_000)
        self.assertEqual(signature[-1], 1)
        self.assertTrue(mine.verify(ec.Signature.parse(signature[:-1]), digest))
        self.assertEqual(reply.sign_with(roots[1]), 1)
        self.assertEqual(finalize_psbt(reply).vout[0].value, 50_000)

        first = fresh()
        self.assertEqual(first.sign_with(roots[2]), 1)
        both = invoke(args, first.to_base64().encode())
        self.assertEqual(both.returncode, 0, both.stderr)
        merged = psbt.PSBT.from_base64(both.stdout.decode().strip())
        self.assertEqual(set(merged.inputs[0].partial_sigs), {mine, roots[2].derive('m/48h/1h/0h/2h/0/4').get_public_key()})
        self.assertIsNotNone(finalize_psbt(merged))

        foreign = [foreign_account(net)]
        other = descriptor.Descriptor.from_string(pair(keys, 3)[0])
        redirected = fresh()
        redirected.outputs[1].script_pubkey = other.derive(0).script_pubkey()
        moved = fresh()
        origin = moved.inputs[0].bip32_derivations[mine]
        moved.inputs[0].bip32_derivations[mine] = psbt.DerivationPath(origin.fingerprint, origin.derivation[:-1] + [5])
        alien = fresh()
        alien.inputs[0].witness_script = other.derive(4).witness_script()
        elsewhere = tx.Transaction(vin=[tx.TransactionInput(b'\x06' * 32, 0)], vout=[tx.TransactionOutput(100_000, other.derive(4).script_pubkey())])
        unowned = fresh()
        unowned.inputs[0].non_witness_utxo = elsewhere
        unowned.inputs[0].witness_utxo = tx.TransactionOutput.parse(elsewhere.vout[0].serialize())
        unowned.inputs[0].txid = elsewhere.txid()
        bare = fresh()
        bare.inputs[0].non_witness_utxo = None
        weak = fresh()
        weak.inputs[0].sighash_type = 3
        for bad, data, reason in [
                (args, result.stdout, b'already signed'), ([*args[:-1], account(pair(keys, 3)[0])], unsigned, b'enrolled multisig script'),
                ([*args[:-1], account(foreign[0])], unsigned, b'not a cosigner'), ([*args[:-1], account(change)], unsigned, b'receive descriptor'),
                ([*args[:-1], account(receive[:-1] + '!')], unsigned, b'receive descriptor'), (args[:-2], unsigned, b'Unsupported output script'),
                ([*args[:-1], os.path.join(ACCOUNTS.name, 'unknown')], unsigned, b'No such file'),
                (args, redirected.to_base64().encode(), b'pays another script'), (args, moved.to_base64().encode(), b'derivation key'),
                (args, alien.to_base64().encode(), b'enrolled multisig script'), (args, unowned.to_base64().encode(), b'enrolled multisig script'),
                (args, bare.to_base64().encode(), b'full previous transaction'), (args, weak.to_base64().encode(), b'unsupported sighash')]:
            refused = invoke(bad, data)
            self.assertNotEqual(refused.returncode, 0, reason)
            self.assertFalse(refused.stdout, reason)
            self.assertIn(reason, refused.stderr)
        code = command(['btc', 'review', *args[2:]], unsigned).stdout.strip().decode()
        cheaper = fresh()
        cheaper.outputs[0].value -= 1
        for reused in [command([*args, '--approve', code], cheaper.to_base64().encode()),
                       command([*args[:-1], account(pair(keys[::-1])[0]), '--approve', code], unsigned),
                       command(['btc', 'sign', '--network', 'regtest', '--approve', code], unsigned)]:
            self.assertNotEqual(reused.returncode, 0)
            self.assertFalse(reused.stdout)
        self.assertEqual(command([*args, '--approve', code], unsigned).returncode, 0)

    def test_combine_multisig(self):
        from embit.finalizer import finalize_psbt
        from multisig_check import pair
        roots = [ROOT, bip32.HDKey.from_seed(b'\x02' * 32), bip32.HDKey.from_seed(b'\x03' * 32)]
        path = 'm/48h/1h/0h/2h/0/4'
        signers = [root.derive(path).get_public_key() for root in roots]
        with tempfile.TemporaryDirectory() as tmp:
            keys, parent, dest, record, build = multisig_plan(tmp, roots)
            unsigned = build('380', record).stdout.decode().strip()
            db = os.path.join(tmp, 'public.db')
            with sqlite3.connect(db) as conn:
                conn.execute("CREATE TABLE plans(id TEXT PRIMARY KEY,name TEXT NOT NULL,network TEXT NOT NULL,tip TEXT NOT NULL,recipients TEXT NOT NULL,rate TEXT NOT NULL,cap TEXT NOT NULL,psbt TEXT NOT NULL,state TEXT NOT NULL DEFAULT 'prepared')")
                conn.execute("INSERT INTO plans(id,name,network,tip,recipients,rate,cap,psbt) VALUES('order','multi','regtest','','','2','380',?)", (unsigned,))

            def run(command_name, *parts):
                return subprocess.run([BINARY.with_name('sigmoid-wallet'), '--db', db, command_name, 'order'],
                                      input='\n'.join(parts).encode(), capture_output=True, timeout=5)

            def partial(root, base=unsigned):
                reply = psbt.PSBT.from_base64(base)
                self.assertEqual(reply.sign_with(root), 1)
                return reply
            own = invoke(['btc', 'sign', '--network', 'regtest', '--account', account(pair(keys)[0])], unsigned.encode())
            self.assertEqual(own.returncode, 0, own.stderr)
            a = own.stdout.decode().strip()
            b, c = (partial(root).to_base64() for root in roots[1:])
            finals = []
            for parts, expected in [((a, b), signers[:2]), ((b, a), signers[:2]), ((c, '', a, b), signers), ((a, a, c), [signers[0], signers[2]])]:
                result = run('combine', *parts)
                self.assertEqual(result.returncode, 0, result.stderr)
                merged = psbt.PSBT.from_base64(result.stdout.decode().strip())
                self.assertEqual(set(merged.inputs[0].partial_sigs), set(expected))
                self.assertEqual(merged.tx.serialize(), psbt.PSBT.from_base64(unsigned).tx.serialize())
                self.assertEqual(run('import-signed', result.stdout.decode().strip()).returncode, 0)
                finals.append(finalize_psbt(merged).serialize())
            self.assertEqual(finals[0], finals[1])

            clash = psbt.PSBT.from_base64(b)
            signature = clash.inputs[0].partial_sigs[signers[1]]
            clash.inputs[0].partial_sigs[signers[1]] = signature[:-2] + bytes([signature[-2] ^ 1]) + signature[-1:]
            stranger = psbt.PSBT.from_base64(unsigned)
            stranger.inputs[0].partial_sigs[roots[1].derive('m/48h/1h/0h/2h/0/5').get_public_key()] = signature
            cheaper = psbt.PSBT.from_base64(unsigned)
            cheaper.outputs[0].value -= 1
            weak = psbt.PSBT.from_base64(b)
            weak.inputs[0].partial_sigs[signers[1]] = signature[:-1] + b'\x02'
            for parts, reason in [((a,), b'Not enough'), ((a, a), b'Not enough'), ((), b'Not enough'), ((a, b, clash.to_base64()), b'conflicts'),
                                  ((a, clash.to_base64()), b'does not verify'),
                                  ((a, stranger.to_base64()), b'outside'), ((a, partial(roots[1], cheaper.to_base64()).to_base64()), b'differs'),
                                  ((a, weak.to_base64()), b'sighash'), ((a, 'not a psbt'), b'Invalid partial')]:
                result = run('combine', *parts)
                self.assertEqual(result.returncode, 1, reason)
                self.assertFalse(result.stdout)
                self.assertIn(reason, result.stderr)
            for single in (a, unsigned):
                self.assertEqual(run('import-signed', single).returncode, 1)

    def test_device_multisig(self):
        from multisig_check import pair
        roots = [ROOT, bip32.HDKey.from_seed(b'\x02' * 32), bip32.HDKey.from_seed(b'\x03' * 32)]
        net = networks.NETWORKS['regtest']
        with tempfile.TemporaryDirectory() as tmp:
            keys, parent, dest, record, build = multisig_plan(tmp, roots)
            unsigned = build('380', record).stdout.decode().strip()
            db = os.path.join(tmp, 'public.db')
            with sqlite3.connect(db) as conn:
                conn.execute("CREATE TABLE plans(id TEXT PRIMARY KEY,name TEXT NOT NULL,network TEXT NOT NULL,tip TEXT NOT NULL,recipients TEXT NOT NULL,rate TEXT NOT NULL,cap TEXT NOT NULL,psbt TEXT NOT NULL,state TEXT NOT NULL DEFAULT 'prepared')")
                conn.execute("INSERT INTO plans(id,name,network,tip,recipients,rate,cap,psbt) VALUES('order','multi','regtest','','','2','380',?)", (unsigned,))

            def run(command_name, data=b'', saved=None):
                if saved is not None:
                    with sqlite3.connect(db) as conn:
                        conn.execute("UPDATE plans SET psbt=? WHERE id='order'", (saved,))
                return subprocess.run([BINARY.with_name('sigmoid-wallet'), '--db', db, command_name, 'order'],
                                      input=data, capture_output=True, timeout=5)
            exported = run('export-device')
            self.assertEqual(exported.returncode, 0, exported.stderr)
            self.assertEqual(exported.stdout.decode().strip(), unsigned)
            plan = psbt.PSBT.from_base64(unsigned)
            summary = exported.stderr.decode().splitlines()
            self.assertEqual(summary[0], 'Plan order on Bitcoin regtest')
            self.assertEqual(summary[1], 'Multisig 2 of 3: ' + ' '.join(root.my_fingerprint.hex() for root in roots))
            paid, kept = [out.script_pubkey.address(net) for out in plan.tx.vout]
            self.assertTrue(summary[2].startswith(paid) and not summary[2].endswith('change'), summary)
            self.assertTrue(summary[3].startswith(kept) and summary[3].endswith('change'), summary)
            self.assertEqual(summary[4], 'Fee  380 sat')

            device = psbt.PSBT.from_base64(exported.stdout.decode().strip())
            self.assertEqual(device.sign_with(roots[1]), 1)
            own = invoke(['btc', 'sign', '--network', 'regtest', '--account', account(pair(keys)[0])], unsigned.encode())
            self.assertEqual(own.returncode, 0, own.stderr)
            merged = run('combine', own.stdout.strip() + b'\n' + device.to_base64().encode())
            self.assertEqual(merged.returncode, 0, merged.stderr)

            def changed(edit):
                request = psbt.PSBT.from_base64(unsigned)
                edit(request)
                return request.to_base64()

            def no_script(request):
                request.inputs[0].witness_script = None

            def no_parent(request):
                request.inputs[0].non_witness_utxo = None

            def fewer(request):
                request.inputs[0].bip32_derivations.pop(roots[2].derive('m/48h/1h/0h/2h/0/4').get_public_key())

            def more(request):
                stranger = bip32.HDKey.from_seed(b'\x09' * 32)
                request.inputs[0].bip32_derivations[stranger.derive('m/48h/1h/0h/2h/0/4').get_public_key()] = psbt.DerivationPath(stranger.my_fingerprint, bip32.parse_path('m/48h/1h/0h/2h/0/4'))

            def moved(request):
                scope = request.inputs[0]
                scope.bip32_derivations = {key: psbt.DerivationPath(origin.fingerprint, origin.derivation[:-1] + [5]) for key, origin in scope.bip32_derivations.items()}

            def other_change(request):
                request.outputs[1].script_pubkey = dest

            def receive_change(request):
                out = request.outputs[1]
                out.bip32_derivations = {key: psbt.DerivationPath(origin.fingerprint, origin.derivation[:-2] + [0, origin.derivation[-1]]) for key, origin in out.bip32_derivations.items()}

            def no_change_script(request):
                request.outputs[1].witness_script = None
            for edit in (no_script, no_parent, fewer, more, moved, other_change, receive_change, no_change_script):
                refused = run('export-device', saved=changed(edit))
                self.assertEqual(refused.returncode, 1, edit.__name__)
                self.assertFalse(refused.stdout, edit.__name__)

    def test_fund_multisig(self):
        from embit.finalizer import finalize_psbt
        from multisig_check import pair
        net = networks.NETWORKS['regtest']
        roots = [bip32.HDKey.from_seed(bytes([seed]) * 32) for seed in (1, 2, 3)]
        with tempfile.TemporaryDirectory() as tmp:
            keys, parent, dest, record, build = multisig_plan(tmp, roots)
            receive, change = pair(keys)
            external, internal = (descriptor.Descriptor.from_string(text) for text in (receive, change))
            for cap, records in [('379', [record]), ('2000', [record.replace(':0:4', ':0:5')]), ('2000', [record.replace(':0:4', ':1:4')])]:
                refused = build(cap, *records)
                self.assertNotEqual(refused.returncode, 0)
                self.assertFalse(refused.stdout)
            result = build('380', record)
            self.assertEqual(result.returncode, 0, result.stderr)
            payment = psbt.PSBT.from_base64(result.stdout.decode().strip())
            self.assertEqual([(out.value, out.script_pubkey) for out in payment.tx.vout],
                             [(50_000, dest), (49_620, internal.derive(0).script_pubkey())])
            self.assertEqual(payment.fee(), 380)
            scope = payment.inputs[0]
            self.assertEqual(scope.non_witness_utxo.txid(), payment.tx.vin[0].txid)
            self.assertEqual(scope.witness_utxo.serialize(), parent.vout[0].serialize())
            for item, branch, side, index in [(scope, external, 0, 4), (payment.outputs[1], internal, 1, 0)]:
                self.assertEqual(item.witness_script, branch.derive(index).witness_script())
                origins = {key.sec(): (origin.fingerprint, origin.derivation) for key, origin in item.bip32_derivations.items()}
                path = f'm/48h/1h/0h/2h/{side}/{index}'
                self.assertEqual(origins, {root.derive(path).get_public_key().sec(): (root.my_fingerprint, bip32.parse_path(path)) for root in roots})
            self.assertFalse(payment.outputs[0].bip32_derivations)
            for root in roots[:2]:
                self.assertEqual(payment.sign_with(root), 1)
            final = finalize_psbt(payment)
            weight = 3 * len(final.serialize()) - 3 * sum(len(vin.witness.serialize()) for vin in final.vin) - 6 + len(final.serialize())
            self.assertLessEqual((weight + 3) // 4 * 2, 380)

    def test_device_package(self):
        from test_wallet import wallet
        fingerprint = ROOT.my_fingerprint
        dest = script.p2wpkh(bip32.HDKey.from_seed(bytes(32)).get_public_key())
        for purpose, wrapper, encode in [(84, 'wpkh', script.p2wpkh), (86, 'tr', script.p2tr)]:
            account = f'm/{purpose}h/0h/0h'

            def build(fp=fingerprint, spend=account + '/0/5', change=account + '/1/3', claimed=None):
                key = ROOT.derive(spend).get_public_key()
                parent = tx.Transaction(vin=[tx.TransactionInput(bytes([purpose]) * 32, 0)],
                                        vout=[tx.TransactionOutput(7, dest), tx.TransactionOutput(100_000, encode(key))])
                kept = ROOT.derive(account + '/1/3').get_public_key()
                request = psbt.PSBT(tx.Transaction(
                    vin=[tx.TransactionInput(parent.txid(), 1)],
                    vout=[tx.TransactionOutput(60_000, dest), tx.TransactionOutput(39_700, encode(kept))]))
                scope = request.inputs[0]
                scope.non_witness_utxo = parent
                scope.witness_utxo = tx.TransactionOutput.parse(parent.vout[1].serialize())
                for item, public, path in [(scope, key, spend), (request.outputs[1], kept, claimed or change)]:
                    origin = psbt.DerivationPath(fp, bip32.parse_path(path))
                    if purpose == 84:
                        item.bip32_derivations[public] = origin
                    else:
                        item.taproot_bip32_derivations[public] = ([], origin)
                        item.taproot_internal_key = public
                return request

            with self.subTest(purpose=purpose), tempfile.TemporaryDirectory() as tmp:
                db = os.path.join(tmp, 'public.db')
                self.assertEqual(wallet('--db', db, 'list').returncode, 0)
                xpub = ROOT.derive(account).to_public().to_base58()
                origin = f"[{fingerprint.hex()}/{purpose}'/0'/0']{xpub}"
                with sqlite3.connect(db) as conn:
                    conn.execute('CREATE TABLE descriptors(name TEXT PRIMARY KEY NOT NULL, receive TEXT NOT NULL, change TEXT NOT NULL)')
                    conn.execute("CREATE TABLE plans(id TEXT PRIMARY KEY,name TEXT NOT NULL,network TEXT NOT NULL,tip TEXT NOT NULL,recipients TEXT NOT NULL,rate TEXT NOT NULL,cap TEXT NOT NULL,psbt TEXT NOT NULL,state TEXT NOT NULL DEFAULT 'prepared')")
                    conn.execute('INSERT INTO descriptors VALUES(?,?,?)', ('device', *(add_checksum(f'{wrapper}({origin}/{branch}/*)') for branch in (0, 1))))
                    conn.execute("INSERT INTO plans(id,name,network,tip,recipients,rate,cap,psbt) VALUES('order','device','mainnet','','','1','1000','')")

                def export(request):
                    with sqlite3.connect(db) as conn:
                        conn.execute("UPDATE plans SET psbt=? WHERE id='order'", (request.to_base64(),))
                    return wallet('--db', db, 'export-device', 'order')

                request = build()
                result = export(request)
                self.assertEqual(result.returncode, 0, result.stderr)
                decoded = psbt.PSBT.from_base64(result.stdout.decode().strip())
                self.assertEqual(decoded.serialize(), request.serialize())
                self.assertEqual(decoded.inputs[0].non_witness_utxo.txid(), decoded.tx.vin[0].txid)
                self.assertNotIn(b'prv', result.stdout + result.stderr)
                paid, kept = [out.script_pubkey.address(NETWORK) for out in request.tx.vout]
                summary = result.stderr.decode().splitlines()
                self.assertEqual(summary[0], 'Plan order on Bitcoin mainnet')
                self.assertTrue(summary[1].startswith(paid) and not summary[1].endswith('change'), summary)
                self.assertTrue(summary[2].startswith(kept) and summary[2].endswith('change'), summary)
                self.assertEqual(summary[3], 'Fee  300 sat')

                def stripped(field):
                    bad = build()
                    setattr(bad.inputs[0], field, None)
                    return bad
                other = build()
                other.inputs[0].non_witness_utxo = tx.Transaction(
                    vin=[tx.TransactionInput(b'\x09' * 32, 0)], vout=request.inputs[0].non_witness_utxo.vout)
                value = build()
                value.inputs[0].witness_utxo.value += 1
                unowned = build()
                unowned.inputs[0].bip32_derivations.clear()
                unowned.inputs[0].taproot_bip32_derivations.clear()
                for bad in [stripped('non_witness_utxo'), stripped('witness_utxo'), other, value, unowned,
                            build(fp=b'\x01\x02\x03\x04'), build(spend=f'm/{purpose}h/0h/1h/0/5'),
                            build(claimed=account + '/0/3'), build(claimed=f'm/{purpose}h/0h/1h/1/3')]:
                    result = export(bad)
                    self.assertEqual(result.returncode, 1, result)
                    self.assertFalse(result.stdout)

                self.assertEqual(export(build()).returncode, 0)

                def returned(reply):
                    return subprocess.run([BINARY.with_name('sigmoid-wallet'), '--db', db, 'import-signed', 'order'],
                                          input=reply.to_base64().encode(), capture_output=True, timeout=5)

                def signed(flag=b'', kind=None, spend=account + '/0/5'):
                    reply = build()
                    scope = reply.inputs[0]
                    if purpose == 84:
                        self.assertEqual(reply.sign_with(ROOT), 1)
                        if flag:
                            key, = scope.partial_sigs
                            scope.partial_sigs[key] = scope.partial_sigs[key][:-1] + flag
                    else:
                        secret = ROOT.derive(spend).key.taproot_tweak(b'')
                        digest = reply.tx.sighash_taproot(0, script_pubkeys=[scope.witness_utxo.script_pubkey],
                                                          values=[scope.witness_utxo.value], sighash=flag[0] if flag else 0)
                        scope.unknown = {b'\x13': secret.schnorr_sign(digest).serialize() + flag}
                    scope.sighash_type = kind
                    return reply

                def flipped(reply):
                    scope = reply.inputs[0]
                    if purpose == 84:
                        key, = scope.partial_sigs
                        body = scope.partial_sigs[key]
                        scope.partial_sigs[key] = body[:-2] + bytes([body[-2] ^ 1]) + body[-1:]
                    else:
                        body = scope.unknown[b'\x13']
                        scope.unknown = {b'\x13': body[:40] + bytes([body[40] ^ 1]) + body[41:]}
                    return reply

                for good in [signed(), signed(kind=1)] + ([signed(flag=b'\x01')] if purpose == 86 else []):
                    result = returned(good)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout.decode().strip(), good.to_base64())
                    self.assertIn(b'verify against plan order', result.stderr)
                cheaper = signed()
                cheaper.outputs[0].value += 1
                stranger = ROOT.derive(account + '/0/6').get_public_key()
                redirected = signed()
                redirected.outputs[0].script_pubkey = script.p2wpkh(stranger)
                foreign = build()
                foreign.inputs[0].partial_sigs[stranger] = bytes([48]) + bytes(70) + b'\x01'
                for bad, reason in [(build(), b'Incomplete'), (cheaper, b'differs'), (redirected, b'differs'),
                                    (foreign, b'outside the saved plan'), (signed(flag=b'\x02'), b'sighash'),
                                    (signed(kind=2), b'sighash'), (signed(kind=3), b'sighash'),
                                    (flipped(signed()), b'does not verify')] + (
                                        [(signed(spend=account + '/0/6'), b'does not verify')] if purpose == 86 else []):
                    result = returned(bad)
                    self.assertEqual(result.returncode, 1, result)
                    self.assertFalse(result.stdout)
                    self.assertIn(reason, result.stderr)

    def test_coin_selection(self):
        from test_wallet import wallet
        address = fixture()[0].tx.vout[0].script_pubkey.address(NETWORK)
        def coin(value, index=0, kind=84, status='free'):
            return f'{"01" * 32}:{index}:{value}:{kind}:{status}'
        def select(*coins, cap=1000, purpose=84):
            return wallet('select', 'mainnet', '1', str(cap), str(purpose), address, '0.0001', *coins)
        exact = select(coin(10110))
        self.assertEqual(exact.stdout.splitlines()[1:], [b'Fee: 110 sat', b'Change: 0 sat'])
        for purpose, floor, fee in [(84, 294, 141), (86, 330, 153)]:
            amount = 10000 + floor + fee
            self.assertIn(f'Change: {floor} sat'.encode(), select(coin(amount), purpose=purpose).stdout)
            small = select(coin(amount - 1), purpose=purpose)
            self.assertEqual(small.stdout.decode().splitlines()[1:], [f'Fee: {fee + floor - 1} sat', 'Change: 0 sat'])
            self.assertNotEqual(select(coin(amount - 1), cap=fee, purpose=purpose).returncode, 0)
        for coins in [[], [coin(10109)], [coin(6000), coin(6000)], [coin(20000, status='locked')]]:
            self.assertNotEqual(select(*coins).returncode, 0)
        choices = [coin(20000, 2, status='pending'), coin(5000), coin(6000, 1, 86)]
        mixed = select(*choices)
        self.assertEqual(mixed.returncode, 0, mixed.stderr)
        self.assertEqual(mixed.stdout, select(*choices).stdout)
        self.assertEqual(mixed.stdout.decode().splitlines()[:2], ['01' * 32 + ':1', '01' * 32 + ':0'])
        self.assertEqual(mixed.stdout.splitlines()[2:], [b'Fee: 199 sat', b'Change: 801 sat'])
        self.assertEqual(select(*choices, coin(20000, 3)).stdout, mixed.stdout)
        self.assertNotEqual(select(coin(5000), coin(2100000000000000, 1)).returncode, 0)

    def test_payment_limits(self):
        from test_wallet import wallet
        request, keys = fixture()
        addr = request.tx.vout[0].script_pubkey.address(NETWORK)
        tr = script.p2tr(keys[1]).address(NETWORK)

        def payment(*outputs, rate='2', cap='1000', network='mainnet', a='1', b='1'):
            return wallet('payment', network, rate, cap, a, b, *outputs)

        for dst, amount in [(addr, '0.00000294'), (tr, '0.00000330')]:
            result = payment(dst, amount)
            self.assertEqual(result.returncode, 0, result.stderr)
        for result in [payment(addr, '0'), payment(addr, '0.00000293'), payment(tr, '0.00000329'),
                       payment(addr, '1.000000001'), payment(addr, '1', network='regtest'),
                       payment(addr, '21000000'), payment(addr, '11000000', tr, '11000000'),
                       payment(addr, '18446744073709551617'), payment(addr, '1', cap='10'),
                       payment(addr, '1', rate='0'), payment(addr, '1', rate='4294967296'),
                       payment(addr, '1', a='0', b='0'), payment(addr, '1', a='1731'),
                       payment(addr, '1', cap='18446744073709551616'), payment()]:
            self.assertNotEqual(result.returncode, 0, result.stdout)

    def test_review_and_sign_mixed_psbt(self):
        unsigned, (segwit, _) = fixture()
        result = invoke(SIGN, unsigned.to_base64().encode())
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(b'Review: btc:mainnet', result.stderr)
        self.assertIn(b'check every output', result.stderr)
        self.assertIn(b'Fee (verified against previous transactions): 300 sat', result.stderr)
        review = result.stderr
        for output in unsigned.tx.vout:
            line = f'{output.script_pubkey.address(NETWORK)}  {output.value} sat'
            _, found, review = review.partition(line.encode())
            self.assertTrue(found, result.stderr)
        signed = psbt.PSBT.from_base64(result.stdout.decode().strip())
        self.assertEqual(signed.tx.serialize(), unsigned.tx.serialize())
        ecdsa = signed.inputs[0].partial_sigs[segwit]
        schnorr = signed.inputs[1].unknown[b'\x13']
        funded = [scope.non_witness_utxo.vout[0] for scope in unsigned.inputs]
        segwit_hash = unsigned.tx.sighash_segwit(0, script.p2pkh(segwit), funded[0].value)
        taproot_hash = unsigned.tx.sighash_taproot(1, [o.script_pubkey for o in funded], [o.value for o in funded])
        self.assertEqual(ecdsa[-1], 1)
        from test_wallet import wallet
        final = signed.tx
        base_size = len(final.serialize())
        final.vin[0].witness = tx.Witness([ecdsa, segwit.sec()])
        final.vin[1].witness = tx.Witness([schnorr])
        actual = 3 * base_size + len(final.serialize())
        args = [v for o in final.vout for v in (o.script_pubkey.address(NETWORK), f'{o.value / 10**8:.8f}')]
        result = wallet('payment', 'mainnet', '2', '1000', '1', '1', *args)
        self.assertEqual(result.returncode, 0, result.stderr)
        total, weight, fee = result.stdout.decode().splitlines()
        self.assertEqual(total, 'Recipients: 299700 sat')
        upper = int(weight.split()[-2])
        self.assertLessEqual(actual, upper)
        self.assertLessEqual(upper - actual, 4)
        self.assertEqual(fee, f'Budgeted fee: {2 * ((upper + 3) // 4)} sat')
        self.assertTrue(segwit.verify(ec.Signature.parse(ecdsa[:-1]), segwit_hash))
        taproot_output = ec.PublicKey.from_xonly(funded[1].script_pubkey.data[2:])
        self.assertTrue(taproot_output.schnorr_verify(ec.SchnorrSig.parse(schnorr), taproot_hash))
        other = unsigned.tx
        other.vout.reverse()
        self.assertFalse(segwit.verify(ec.Signature.parse(ecdsa[:-1]), other.sighash_segwit(0, script.p2pkh(segwit), funded[0].value)))
        reversed_hash = other.sighash_taproot(1, [o.script_pubkey for o in funded], [o.value for o in funded])
        self.assertFalse(taproot_output.schnorr_verify(ec.SchnorrSig.parse(schnorr), reversed_hash))

    def test_rejects_invalid_requests(self):
        for error, alter in [
            (b'full previous transactions', lambda p: setattr(p.inputs[1], 'non_witness_utxo', None)),
            (b'Wrong previous transaction', lambda p: setattr(p.inputs[0].non_witness_utxo, 'locktime', 1)),
            (b'Missing previous output', lambda p: setattr(p.inputs[0], 'vout', 1)),
            (b'Conflicting UTXO data', lambda p: setattr(p.inputs[0].witness_utxo, 'value', 100_001)),
            (b'Duplicate input', lambda p: setattr(p.inputs[1], 'txid', p.inputs[0].txid)),
            (b'Outputs exceed inputs', lambda p: setattr(p.outputs[0], 'value', 100_001)),
            (b'Amount out of range', lambda p: setattr(p.outputs[0], 'value', 21_000_000 * 100_000_000 + 1)),
            (b'Unsupported output script', lambda p: setattr(p.outputs[0], 'script_pubkey', script.Script(b'\x6a'))),
            (b'Unsupported sighash', lambda p: setattr(p.inputs[1], 'sighash_type', 0x81)),
            (b'PSBT v2 transaction fields', lambda p: setattr(p.inputs[0], 'unknown', {b'\x0f': b'\x01\x00\x00\x00'})),
        ]:
            with self.subTest(error=error):
                request, _ = fixture()
                alter(request)
                result = command([*SIGN, '--approve', '0' * 64], request.to_base64().encode())
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn(error, result.stderr)
                self.assertFalse(result.stdout)

    def test_network_and_approval_binding(self):
        for args in [
            ['btc', 'address', *MAIN, '--path', "m/84'/1'/0'/0/0"],
            ['btc', 'xpub', '--network', 'signet', '--path', "m/86'/0'/0'"],
            ['btc', 'address', '--path', "m/84'/0'/0'/0/0"],
        ]:
            result = command(args)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(result.stdout)
        for coin, network in [(1, 'mainnet'), (0, 'signet')]:
            request, _ = fixture(coin)
            result = command(['btc', 'review', '--network', network], request.to_base64().encode())
            self.assertIn(b'path for the selected network', result.stderr)
            self.assertEqual(result.returncode, 1)
            self.assertFalse(result.stdout)
        request, _ = fixture()
        data = request.to_base64().encode()
        suffix = ROOT.sec().hex().encode() + b'\n' + data
        review = command(REVIEW, data)
        self.assertEqual(review.returncode, 0, review.stderr)
        self.assertEqual(review.stdout.strip(), hashlib.sha256(b'sigmoid-review-v1\nbtc:mainnet\n' + suffix).hexdigest().encode())
        wrong_code = hashlib.sha256(b'sigmoid-review-v1\nbtc:signet\n' + suffix).hexdigest()
        result = command([*SIGN, '--approve', wrong_code], data)
        self.assertIn(b'Approval mismatch', result.stderr)
        self.assertEqual(result.returncode, 1)
        self.assertFalse(result.stdout)


if __name__ == '__main__':
    unittest.main()
