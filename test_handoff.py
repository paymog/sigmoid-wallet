import base64
import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import tempfile
import unittest

import rlp
from embit import bip32, psbt

from check import BINARY, command
from multisig_check import pair
from test_btc import ROOT, account, multisig_plan
from test_eth import FIELDS, envelope
from test_hype import ACTION
from test_profiles import ETH, PATH
from test_results import unique, view
from test_sol import BLOCKHASH, MESSAGE, PAYER, UNSIGNED
from test_wallet import wallet


class Handoff(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name) / 'public.db'
        self.args = ('--db', str(self.db))
        self.assertEqual(wallet(*self.args, 'list').returncode, 0)

    def result(self, cmd, *args, data=b'', reject=False):
        before = self.db.read_bytes()
        if cmd == 'plan':
            proc = view(*self.args, cmd, *args)
        else:
            proc = subprocess.run([BINARY.with_name('sigmoid-wallet'), *self.args, cmd, *args],
                                  capture_output=True, input=data, timeout=10)
        self.assertEqual(before, self.db.read_bytes())
        self.assertEqual(proc.returncode == 0, not reject, proc)
        self.assertEqual(proc.stderr, b'')
        doc = json.loads(proc.stdout, object_pairs_hook=unique)
        self.assertEqual((doc['version'], doc['command'], doc['ok']), (1, cmd, not reject))
        return doc['error' if reject else 'result']

    def test_missing_plan(self):
        self.assertEqual(wallet(*self.args, 'create', 'alice', 'eth', '--network', 'sepolia', ETH,
                                '--path', PATH).returncode, 0)
        for cmd, options in [('validate-return', []), ('submit-plan', ['8545'])]:
            error = self.result(cmd, '1', 'absent', '0' * 64, 'alice', 'sepolia', *options, reject=True)
            self.assertEqual(error, {'code': 'no_plan', 'message': 'No plan named absent'})

    def sign(self, plan, path=None):
        self.assertEqual(plan['state'], 'prepared')
        self.assertIs(plan['submitted'], False)
        self.assertIs(plan['confirmed'], False)
        frame = 'sigmoid:1:'
        for field in ('chain', 'network', 'address', 'name'):
            frame += ''.join('+' + c for c in plan[field]) + ';'
        payload = plan['payload'].encode()
        self.assertEqual(hashlib.sha256(frame.encode() + payload).hexdigest(), plan['identity'])
        review, sign = (plan['signer'][step].copy() for step in ('review', 'sign'))
        self.assertEqual(review[:3], ['sigmoid', plan['chain'], 'review'])
        self.assertEqual(sign, ['sigmoid', plan['chain'], 'sign', *review[3:], '--approve', 'CODE'])
        if path:
            for args in (review, sign):
                args[args.index('FILE')] = path
        checked = command(review[1:], payload)
        self.assertEqual(checked.returncode, 0, checked.stderr)
        signed = command([*sign[1:-1], checked.stdout.strip().decode()], payload)
        self.assertEqual(signed.returncode, 0, signed.stderr)
        return signed.stdout

    def validate(self, plan, signed, reject=False):
        args = ('1', plan['name'], plan['identity'], plan['profile'], plan['network'])
        result = self.result('validate-return', *args, data=signed, reject=reject)
        if not reject:
            self.assertEqual(result['identity'], plan['identity'])
            self.assertIs(result['signed'], True)
            self.assertIs(result['submitted'], False)
            self.assertIs(result['confirmed'], False)
            self.assertEqual(self.result('plan', plan['name']), plan)

    def test_bitcoin_quorum(self):
        roots = [ROOT, bip32.HDKey.from_seed(b'\x02' * 32), bip32.HDKey.from_seed(b'\x03' * 32)]
        keys, _, _, record, build = multisig_plan(self.db.parent, roots)
        unsigned = build('380', record).stdout.decode().strip()
        with sqlite3.connect(self.db) as db:
            db.execute('CREATE TABLE plans(id TEXT PRIMARY KEY,name TEXT,network TEXT,psbt TEXT,cap TEXT,state TEXT)')
            db.execute("INSERT INTO plans VALUES('btc','multi','regtest',?,'380','prepared')", (unsigned,))
        plan = self.result('plan', 'btc')
        self.assertEqual(plan['payload'], unsigned)
        partial = self.sign(plan, account(pair(keys)[0]))
        self.validate(plan, partial, reject=True)
        signed = psbt.PSBT.from_base64(partial.decode().strip())
        self.assertEqual(signed.sign_with(roots[1]), 1)
        self.validate(plan, signed.to_base64().encode())
        with sqlite3.connect(self.db) as db:
            db.execute("UPDATE plans SET state='abandoned'")
        self.assertEqual(self.result('plan', 'btc'), dict(plan, state='abandoned'))
        self.validate(plan, signed.to_base64().encode(), reject=True)

    def test_evm_guard(self):
        with sqlite3.connect(self.db) as db:
            db.execute("INSERT INTO profiles VALUES('alice','eth','sepolia',?,?)", (ETH, PATH))
            db.execute('CREATE TABLE evm_plans(id TEXT PRIMARY KEY,name TEXT,sender TEXT,raw TEXT,state TEXT)')
            db.execute("INSERT INTO profiles VALUES('bob','hype','testnet',?,?)", (ETH, PATH))
            data = bytes.fromhex('a9059cbb') + bytes(12) + b'\x34' * 20 + (1).to_bytes(32)
            token = 'erc20:0x02' + rlp.encode([998, 1, 2, 3, 100000, b'\x12' * 20, 0, data, []]).hex()
            db.execute("INSERT INTO evm_plans VALUES('token','bob',?,?,'prepared')", (ETH.lower(), token))
            for name, fields in [('rent', FIELDS), ('later', (FIELDS[0], b'\x01', *FIELDS[2:]))]:
                db.execute("INSERT INTO evm_plans VALUES(?,'alice',?,?,'prepared')",
                           (name, ETH.lower(), '0x' + envelope(fields).hex()))
        hyper = self.result('plan', 'token')
        self.assertEqual(hyper['payload'], token)
        self.validate(hyper, self.sign(hyper))
        plan = self.result('plan', 'rent')
        signed = self.sign(plan)
        self.validate(plan, signed)
        self.validate(self.result('plan', 'later'), signed, reject=True)
        args = ['1', 'rent', plan['identity'], 'alice', 'sepolia']
        for i, value in enumerate(['2', 'later', '0' * 64, 'bob', 'mainnet']):
            wrong = args.copy()
            wrong[i] = value
            for cmd, extra in [('validate-return', []), ('submit-plan', ['8545'])]:
                self.assertEqual(self.result(cmd, *wrong, *extra, data=signed, reject=True)['code'], 'usage')
        self.result('submit-plan', *args, data=signed, reject=True)
        self.result('validate-return', *args, '8545', data=signed, reject=True)
        denied = view(*self.args, 'submit-plan', *args, '8545')
        self.assertNotEqual(denied.returncode, 0)
        self.assertEqual(json.loads(denied.stdout)['error']['code'], 'unsupported')
        with sqlite3.connect(self.db) as db:
            db.execute('CREATE TABLE evm_attempts(plan TEXT PRIMARY KEY,txid TEXT,signed TEXT)')
            db.execute("INSERT INTO evm_attempts VALUES('rent','hash',?)", (signed,))
        self.assertEqual(self.result('plan', 'rent'), dict(plan, state='attempting', submitted=None))
        self.result('submit-plan', *args, '8545', data=signed, reject=True)
        with sqlite3.connect(self.db) as db:
            db.execute("UPDATE evm_plans SET state='confirmed at 3 hash'")
        self.assertEqual(self.result('plan', 'rent'), dict(plan, state='confirmed at 3 hash', submitted=True, confirmed=True))

    def test_solana(self):
        with sqlite3.connect(self.db) as db:
            db.execute("INSERT INTO profiles VALUES('alice','sol','devnet',?,?)", (PAYER.decode(), "m/44'/501'/0'/0'"))
            db.execute('CREATE TABLE sol_plans(id TEXT PRIMARY KEY,name TEXT,network TEXT,payer TEXT,hash TEXT,message TEXT)')
            db.execute("INSERT INTO sol_plans VALUES('sol','alice','devnet',?,?,?)",
                       (PAYER.decode(), BLOCKHASH, base64.b64encode(MESSAGE).decode()))
        plan = self.result('plan', 'sol')
        self.assertEqual(plan['payload'], base64.b64encode(UNSIGNED + MESSAGE).decode())
        self.validate(plan, self.sign(plan))
        self.validate(plan, plan['payload'].encode(), reject=True)
        with sqlite3.connect(self.db) as db:
            db.execute('CREATE TABLE sol_attempts(plan TEXT PRIMARY KEY,state TEXT)')
            db.execute("INSERT INTO sol_attempts VALUES('sol',NULL)")
        self.assertEqual(self.result('plan', 'sol'), dict(plan, state='attempting', submitted=None))

    def test_hypercore(self):
        action = {k: ACTION[k] for k in ('type', 'hyperliquidChain', 'signatureChainId', 'token', 'destination', 'amount', 'time')}
        with sqlite3.connect(self.db) as db:
            db.execute("INSERT INTO profiles VALUES('alice','hype','testnet',?,?)", (ETH, PATH))
            db.execute('CREATE TABLE hyper_plans(id TEXT PRIMARY KEY,network TEXT,sender TEXT,action TEXT,state TEXT)')
            db.execute("INSERT INTO hyper_plans VALUES('rent','testnet',?,?,'prepared')",
                       (ETH.lower(), json.dumps(action, separators=(',', ':'))))
        plan = self.result('plan', 'rent')
        signed = self.sign(plan)
        self.validate(plan, signed)
        self.validate(plan, signed.replace(b'1.23456789', b'1.23456788'), reject=True)
        with sqlite3.connect(self.db) as db:
            db.execute("INSERT INTO profiles SELECT 'bob',chain,network,address,path FROM profiles")
        self.assertEqual(self.result('plan', 'rent', reject=True)['code'], 'usage')
        with sqlite3.connect(self.db) as db:
            db.execute('CREATE TABLE plans(id TEXT PRIMARY KEY)')
            db.execute("INSERT INTO plans VALUES('rent')")
        ambiguous = self.result('plan', 'rent', reject=True)
        self.assertEqual(ambiguous['code'], 'usage')
        for chain in ('bitcoin', 'hypercore'):
            self.assertIn(chain, ambiguous['message'])
