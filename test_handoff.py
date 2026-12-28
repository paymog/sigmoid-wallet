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

from check import BINARY, command, invoke
import vault
from test_swap import request
from multisig_check import pair
from test_btc import ROOT, account, multisig_plan
from test_eth import FIELDS, envelope
from test_hype import ACTION
from test_profiles import ETH, PATH
from test_results import unique, view
from test_sol import BLOCKHASH, MESSAGE, PAYER, UNSIGNED
from test_spl import BLOCK, MINT, OWNER, packet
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
        if cmd in ('plan', 'plans', 'payments', 'review', 'outcome'):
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

    def check_payments(self, profile, good, bad):
        result = self.result('payments', profile)
        self.assertEqual(result['plans'], sorted(good + bad))
        self.assertEqual([r['name'] for r in result['rows']], result['plans'])
        for row in result['rows']:
            name = row['name']
            if name in good:
                self.assertEqual(row, self.result('outcome', name))
            else:
                self.assertEqual(set(row), {'name', 'error'})
                self.assertTrue(row['error'])

    def test_missing_plan(self):
        self.assertEqual(wallet(*self.args, 'create', 'alice', 'eth', '--network', 'sepolia', ETH,
                                '--path', PATH).returncode, 0)
        for cmd, options in [('validate-return', []), ('submit-plan', ['8545'])]:
            error = self.result(cmd, '1', 'absent', '0' * 64, 'alice', 'sepolia', *options, reject=True)
            self.assertEqual(error, {'code': 'no_plan', 'message': 'No plan named absent'})

    def compare_review(self, plan, checked):
        facts = self.result('review', plan['name'])
        for key in ('identity', 'profile', 'name', 'chain', 'network', 'state'):
            self.assertEqual(facts[key], plan[key])
        self.assertIn(plan['name'], self.result('plans', plan['profile'])['plans'])
        self.assertNotIn('fail', [check['result'] for check in facts['checks']])
        text = checked.stderr.decode()
        for output in facts['outputs']:
            to, amount, asset = output['to'], output['amount'], output['asset']
            self.assertIn(to, text)
            if asset['id']:
                self.assertIn(asset['id'], text)
            if plan['chain'] == 'btc':
                self.assertIn(f'{to}  {amount} sat', text)
                self.assertIn(f"{facts['fee']['amount']} sat", text)
            elif asset['id'] and asset['id'].startswith('HYPE:'):
                whole, part = divmod(int(amount), 10**8)
                self.assertIn(f'{whole}.{part:08d} HYPE to {to}', text)
            elif asset['id']:
                self.assertIn(f'Base units: {amount}', text)
            elif plan['chain'] == 'sol':
                self.assertIn(f'{to}  {amount} lamports', text)
            else:
                self.assertIn(f': {amount} wei', text)
        return facts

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
        self.compare_review(plan, checked)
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

    def test_shared_fingerprint(self):
        roots = [ROOT, ROOT, bip32.HDKey.from_seed(b'\x03' * 32)]
        _, _, _, record, build = multisig_plan(self.db.parent, roots, (0, 1, 0))
        unsigned = build('380', record).stdout.decode().strip()
        partial = psbt.PSBT.from_base64(unsigned)
        with sqlite3.connect(self.db) as db:
            db.execute('CREATE TABLE plans(id TEXT PRIMARY KEY,name TEXT,network TEXT,psbt TEXT,state TEXT)')
            db.execute("INSERT INTO plans VALUES('btc','multi','regtest',?,'prepared')", (unsigned,))
        plan = self.result('plan', 'btc')
        self.assertEqual(partial.sign_with(ROOT), 2)
        del partial.inputs[0].partial_sigs[ROOT.derive('m/48h/1h/0h/2h/0/4').get_public_key()]
        report = self.result('cosigners', '1', 'btc', plan['identity'], 'multi', 'regtest',
                             data=partial.to_base64().encode())
        self.assertFalse(report['complete'])
        self.assertEqual({s['path']: s['signed'] for s in report['cosigners']
                          if s['fingerprint'] == ROOT.my_fingerprint.hex()},
                         {"m/48'/1'/0'/2'": False, "m/48'/1'/1'/2'": True})

    def test_bitcoin_quorum(self):
        roots = [ROOT, bip32.HDKey.from_seed(b'\x02' * 32), bip32.HDKey.from_seed(b'\x03' * 32)]
        keys, _, _, record, build = multisig_plan(self.db.parent, roots)
        unsigned = build('380', record).stdout.decode().strip()
        with sqlite3.connect(self.db) as db:
            db.execute('CREATE TABLE plans(id TEXT PRIMARY KEY,name TEXT,network TEXT,psbt TEXT,cap TEXT,state TEXT,recipients TEXT)')
            first = psbt.PSBT.from_base64(unsigned).tx.vout[0].serialize().hex()
            db.execute("INSERT INTO plans VALUES('btc','multi','regtest',?,'380','prepared',?)", (unsigned, first))
        plan = self.result('plan', 'btc')
        self.assertEqual(plan['payload'], unsigned)
        partial = self.sign(plan, account(pair(keys)[0]))
        self.validate(plan, partial, reject=True)
        args = ('1', 'btc', plan['identity'], 'multi', 'regtest')

        def check(parts, count):
            report = self.result('cosigners', *args, data=b'\n'.join(parts))
            self.assertEqual(report['identity'], plan['identity'])
            self.assertEqual(report['threshold'], 2)
            self.assertIs(report['complete'], count >= 2)
            self.assertEqual({s['fingerprint']: s['signed'] for s in report['cosigners']},
                             {root.my_fingerprint.hex(): i < count for i, root in enumerate(roots)})

        check([], 0)
        check([partial, partial], 1)
        self.result('cosigners', *args, data=unsigned.encode(), reject=True)
        self.result('cosigners', '1', 'btc', '0' * 64, 'multi', 'regtest', data=partial, reject=True)
        signed = psbt.PSBT.from_base64(partial.decode().strip())
        self.assertEqual(signed.sign_with(roots[1]), 1)
        self.validate(plan, signed.to_base64().encode())
        check([signed.to_base64().encode()], 2)
        key, sig = next(iter(signed.inputs[0].partial_sigs.items()))
        signed.inputs[0].partial_sigs[key] = sig[:-2] + bytes([sig[-2] ^ 1]) + sig[-1:]
        self.result('cosigners', *args, data=signed.to_base64().encode(), reject=True)
        reordered = psbt.PSBT.from_base64(unsigned)
        reordered.outputs.reverse()
        with sqlite3.connect(self.db) as db:
            db.execute("INSERT INTO plans VALUES('reordered','multi','regtest',?,'380','prepared',?)", (reordered.to_base64(), first))
        second = self.result('plan', 'reordered')
        self.sign(second, account(pair(keys)[0]))
        self.assertEqual([o['role'] for o in self.result('review', 'reordered')['outputs']], ['change', 'recipient'])
        with sqlite3.connect(self.db) as db:
            db.execute("UPDATE plans SET state='abandoned'")
        self.assertEqual(self.result('plan', 'btc'), dict(plan, state='abandoned'))
        self.validate(plan, signed.to_base64().encode(), reject=True)
        with sqlite3.connect(self.db) as db:
            db.execute("UPDATE plans SET state='prepared' WHERE id='reordered'")
            db.execute("INSERT INTO plans VALUES('broken','multi','regtest','bad','380','prepared','')")
            db.execute("INSERT INTO plans VALUES('other','multi','signet',?,'380','prepared','')", (unsigned,))
        self.check_payments('multi', ['btc', 'reordered'], ['broken', 'other'])

    def test_vault_handoff(self):
        with sqlite3.connect(self.db) as db:
            db.execute("INSERT INTO profiles VALUES('alice','eth','mainnet',?,?)", (ETH, PATH))
            db.execute('CREATE TABLE evm_plans(id TEXT PRIMARY KEY,name TEXT,sender TEXT,raw TEXT,state TEXT,original TEXT)')
            db.execute('CREATE TABLE vault_plans(plan TEXT PRIMARY KEY,vault TEXT,asset TEXT,direction TEXT,preview TEXT)')
            db.execute("INSERT INTO vault_plans VALUES('exit',?,?,'redeem',?)", (vault.VAULT, vault.ASSET, f'0x{1:064x}'))
            for nonce in (0, 128):
                payload = request(vault.redeem(ETH, 1), nonce=nonce, gas=21000, tip=2**216, cap=2**216)
                db.execute("INSERT OR REPLACE INTO evm_plans VALUES('exit','alice',?,?,'prepared','exit')",
                           (ETH.lower(), payload.decode()))
                db.commit()
                plan = self.result('plan', 'exit')
                signed = invoke(plan['signer']['sign'][1:-2], payload).stdout.strip()
                self.validate(plan, signed)
                if not nonce:
                    self.assertTrue(signed.startswith(b'0x02f8ff'))
                    self.validate(plan, b'0x02f90100' + signed[8:], reject=True)
                else:
                    self.assertTrue(signed.startswith(b'0x02f90100'))
            db.execute('UPDATE vault_plans SET preview=?', (f'0x{2:064x}',))
            db.commit()
            self.validate(plan, signed, reject=True)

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
            db.execute("UPDATE evm_plans SET state='missing' WHERE id='rent'")
            db.execute("UPDATE evm_attempts SET signed=?", (signed.decode().strip(),))
            db.commit()
            self.result('validate-return', *args, data=signed, reject=True)
            self.result('validate-return', *args, '--retry', data=signed)
            db.execute("UPDATE evm_attempts SET signed='different'")
            db.commit()
            self.result('validate-return', *args, '--retry', data=signed, reject=True)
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
            db.execute('CREATE TABLE sol_attempts(plan TEXT PRIMARY KEY,state TEXT,signature TEXT)')
            db.execute("INSERT INTO sol_attempts VALUES('sol',NULL,'signature')")
        self.assertEqual(self.result('plan', 'sol'), dict(plan, state='attempting', submitted=None))
        with sqlite3.connect(self.db) as db:
            for state, outcome, actions in [(None, 'uncertain', []), ('submitted', 'submitted', []),
                                            ('processed', 'submitted', []), ('confirmed', 'confirmed', []),
                                            ('finalized', 'finalized', []), ('failed', 'failed', []),
                                            ('missing', 'uncertain', ['retry']), ('expired', 'expired', ['new_plan'])]:
                db.execute('UPDATE sol_attempts SET state=?', (state,))
                db.commit()
                result = self.result('outcome', 'sol')
                self.assertEqual((result['outcome'], result['actions']), (outcome, actions))

    def test_review_varied_payments(self):
        with sqlite3.connect(self.db) as db:
            db.execute("INSERT INTO profiles VALUES('evm','hype','testnet',?,?)", (ETH, PATH))
            db.execute("INSERT INTO profiles VALUES('sol','sol','devnet',?,?)", (PAYER.decode(), "m/44'/501'/0'/0'"))
            db.execute('CREATE TABLE evm_plans(id TEXT PRIMARY KEY,name TEXT,sender TEXT,raw TEXT,state TEXT)')
            db.execute('CREATE TABLE sol_plans(id TEXT PRIMARY KEY,name TEXT,network TEXT,payer TEXT,hash TEXT,message TEXT)')
            db.execute('CREATE TABLE hyper_plans(id TEXT PRIMARY KEY,network TEXT,sender TEXT,action TEXT,state TEXT)')
            db.execute('CREATE TABLE spl(name,mint,id,network,scale)')
            db.execute("INSERT INTO spl VALUES('sol',?,'coin','devnet','9')", (str(MINT),))
            for i in (1, 17):
                data = bytes.fromhex('a9059cbb') + bytes(12) + bytes([i])*20 + i.to_bytes(32)
                for kind, to, value, call in [('deposit', b'\x22'*20, i*10**10, b''),
                                              ('native', bytes([i])*20, i, b''),
                                              ('token', b'\x43'*20, 0, data)]:
                    raw = '0x02' + rlp.encode([998, i, 2, 3, 100000, to, value, call, []]).hex()
                    db.execute("INSERT INTO evm_plans VALUES(?,'evm',?,?,'prepared')",
                               (kind+str(i), ETH.lower(), 'erc20:'+raw if call else raw))
                action = dict(ACTION, amount=f'1.{i:08d}')
                db.execute("INSERT INTO hyper_plans VALUES(?,'testnet',?,?,'prepared')",
                           (f'spot{i}', ETH.lower(), json.dumps(action, separators=(',', ':'))))
                for kind, blockhash, msg in [('sol', BLOCKHASH, MESSAGE[:-8] + i.to_bytes(8, 'little')),
                                             ('spl', str(BLOCK), base64.b64decode(packet(amount=i)[4:])[65:])]:
                    encoded = base64.b64encode(msg).decode()
                    db.execute("INSERT INTO sol_plans VALUES(?,'sol','devnet',?,?,?)",
                               (kind+str(i), PAYER.decode(), blockhash, 'spl:'+encoded if kind == 'spl' else encoded))
        for profile in ('evm', 'sol'):
            names = self.result('plans', profile)['plans']
            self.assertEqual(len(names), 8 if profile == 'evm' else 4)
            for name in names:
                plan = self.result('plan', name)
                checked = command(plan['signer']['review'][1:], plan['payload'].encode())
                self.assertEqual(checked.returncode, 0, checked.stderr)
                facts = self.compare_review(plan, checked)
                self.assertIsNone(facts['fee']['cap'])
                if name.startswith('spl'):
                    self.assertEqual(facts['outputs'][0]['to'], str(OWNER))
                    self.assertEqual(facts['outputs'][0]['asset'], dict(kind='token', id=str(MINT), decimals=9, name='coin'))
                if profile == 'evm' and not name.startswith('spot'):
                    self.assertEqual(facts['fee']['amount'], '300000')
        with sqlite3.connect(self.db) as db:
            db.execute("UPDATE evm_plans SET raw='0x02ff' WHERE id='native1'")
            db.execute("UPDATE spl SET scale='2'")
        self.assertIsNone(self.result('review', 'spl1')['outputs'][0]['asset']['decimals'])
        self.assertEqual(self.result('review', 'native1', reject=True)['code'], 'storage')
        with sqlite3.connect(self.db) as db:
            db.executescript("""
                CREATE TABLE evm_attempts(plan TEXT PRIMARY KEY,txid TEXT);
                INSERT INTO evm_attempts VALUES('native17','hash');
                UPDATE evm_plans SET state='submitted' WHERE id='native17';
                UPDATE evm_plans SET sender='other' WHERE id='deposit1';
                CREATE TABLE sol_attempts(plan TEXT PRIMARY KEY,state TEXT,signature TEXT);
                INSERT INTO sol_attempts VALUES('sol17','finalized','signature');
                UPDATE sol_plans SET message='AAAA' WHERE id='sol1';
                UPDATE sol_plans SET message='!' WHERE id='spl1';
                UPDATE hyper_plans SET state='accepted' WHERE id='spot17';
                UPDATE hyper_plans SET action='{}' WHERE id='spot1';
            """)
        self.check_payments('evm', ['native17', 'deposit17', 'token1', 'token17', 'spot17'],
                            ['native1', 'deposit1', 'spot1'])
        self.check_payments('sol', ['sol17', 'spl17'], ['sol1', 'spl1'])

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
            for state, outcome in [('prepared', 'unsent'), ('accepted', 'submitted'), ('ambiguous', 'uncertain'),
                                   ('rejected', 'failed'), ('confirmed', 'finalized')]:
                db.execute('UPDATE hyper_plans SET state=?', (state,))
                db.commit()
                result = self.result('outcome', 'rent')
                self.assertEqual((result['outcome'], result['actions']), (outcome, []))
            db.execute("INSERT INTO profiles SELECT 'bob',chain,network,address,path FROM profiles")
        self.assertEqual(self.result('plan', 'rent', reject=True)['code'], 'usage')
        with sqlite3.connect(self.db) as db:
            db.execute('CREATE TABLE plans(id TEXT PRIMARY KEY)')
            db.execute("INSERT INTO plans VALUES('rent')")
        ambiguous = self.result('plan', 'rent', reject=True)
        self.assertEqual(ambiguous['code'], 'usage')
        for chain in ('bitcoin', 'hypercore'):
            self.assertIn(chain, ambiguous['message'])
