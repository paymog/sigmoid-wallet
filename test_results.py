import json
from pathlib import Path
import re
import socket
import sqlite3
import subprocess
import tempfile
import time
import unittest

from embit.transaction import Transaction, TransactionInput, TransactionOutput, Script

from check import BINARY, PHRASE
from test_profiles import ETH, PATH
from test_wallet import wallet


BIG = '9007199254740993'
ODD = 'a"\\\nλ'


def view(*args):
    return subprocess.run([BINARY.with_name('sigmoid-view'), *args], stdin=subprocess.DEVNULL,
                          capture_output=True, timeout=5)


def check_fee_cap(args, plan, cap):
    result = json.loads(view(*args, 'review', plan).stdout)['result']
    assert result['fee']['cap'] == (None if cap is None else str(cap)), result
    checks = [c for c in result['checks'] if c['name'] == 'Fee is within the saved cap']
    expected = 'pass' if cap is None or int(result['fee']['amount']) <= cap else 'fail'
    assert [c['result'] for c in checks] == ([] if cap is None else [expected]), result
    return result['identity']


def check_bad_caps(args, table, bits):
    with sqlite3.connect(args[1]) as db:
        def change(value):
            db.execute(f"UPDATE {table} SET fee_cap=? WHERE id='rent'", (value,))
            db.commit()

        original, = db.execute(f"SELECT fee_cap FROM {table} WHERE id='rent'").fetchone()
        identity = check_fee_cap(args, 'rent', int(original))
        change('1')
        assert check_fee_cap(args, 'rent', 1) == identity
        for bad in ('', '01', '-1', '1.0', '1e9', '99999999\x00x', b'99999999', str(1 << bits)):
            change(bad)
            result = view(*args, 'review', 'rent')
            assert result.returncode and json.loads(result.stdout)['error']['code'] == 'storage', (bad, result)
        change(original)


def check_refresh(args, sync, query, table):
    def saved():
        result = json.loads(view(*args, *query).stdout)['result']
        if len(query) == 3:
            assert json.loads(view(*args, 'tokens', query[1]).stdout)['result']['tokens'] == [result]
        return result

    def refresh():
        start = int(time.time())
        proc = sync()
        end = int(time.time())
        assert proc.returncode == 0, proc.stderr
        result = saved()
        assert start <= int(result['refreshed_at']) <= end, result
        return result

    first = refresh()
    time.sleep(max(0, int(first['refreshed_at']) + 1.01 - time.time()))
    second = refresh()
    assert int(second['refreshed_at']) > int(first['refreshed_at'])
    event = 'UPDATE' if table in ('erc20', 'spl') else 'INSERT'
    with sqlite3.connect(args[1]) as db:
        db.execute(f"""CREATE TRIGGER interrupt_refresh AFTER {event} ON {table}
                       BEGIN SELECT RAISE(FAIL,'interrupted refresh'); END""")
    failed = sync()
    assert failed.returncode and b'interrupted refresh' in failed.stderr, failed
    assert saved() == second
    with sqlite3.connect(args[1]) as db:
        db.execute('DROP TRIGGER interrupt_refresh')


def check_payment_time(args, plan, *command):
    def saved():
        before = Path(args[1]).read_bytes()
        result = json.loads(view(*args, 'outcome', plan).stdout)['result']
        assert Path(args[1]).read_bytes() == before
        return result

    def check():
        start = int(time.time())
        proc = wallet(*args, *command)
        end = int(time.time())
        assert not proc.returncode, proc.stderr
        result = saved()
        at = result['checked_at']
        assert isinstance(at, str) and start <= int(at) <= end, result
        return result

    assert saved()['checked_at'] is None
    first = check()
    time.sleep(max(0, int(first['checked_at']) + 1.01 - time.time()))
    port = command.index('--port') + 1 if '--port' in command else 2
    with socket.socket() as closed:
        closed.bind(('127.0.0.1', 0))
        failed = wallet(*args, *command[:port], str(closed.getsockname()[1]), *command[port+1:])
        assert failed.returncode, failed
    assert saved() == first
    second = check()
    assert int(second['checked_at']) > int(first['checked_at'])
    assert second == dict(first, checked_at=second['checked_at'])
    return second


def without_previews(path):
    with sqlite3.connect(path) as db:
        return [line for line in db.iterdump()
                if not line.startswith(('CREATE TABLE previews(', 'INSERT INTO "previews" VALUES('))]


def stored_preview(test, args, plan, report):
    saved = json.loads(view(*args, 'preview', plan).stdout)['result']
    test.assertEqual(saved['binding'], 'current', saved)
    test.assertEqual(saved['report'], report)
    test.assertEqual(saved['identity'], json.loads(view(*args, 'plan', plan).stdout)['result']['identity'])
    test.assertGreater(int(saved['at']), 0)
    return saved


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError('duplicate field')
    return obj


def reject(number):
    raise ValueError(number)


class Results(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name) / 'wallet.db'
        self.args = ('--db', str(self.db))
        self.assertEqual(wallet(*self.args, 'list').returncode, 0)

    def result(self, command, *args, error=None):
        before = self.db.read_bytes()
        proc = view(*self.args, command, *args)
        self.assertEqual(self.db.read_bytes(), before)
        self.assertEqual(proc.returncode == 0, error is None, proc)
        self.assertTrue(proc.stdout.endswith(b'\n'), proc)
        self.assertEqual(proc.stdout.count(b'\n'), 1)
        self.assertEqual(proc.stderr, b'')
        doc = json.loads(proc.stdout, object_pairs_hook=unique, parse_float=reject, parse_constant=reject)
        version = doc.pop('version')
        self.assertIs(type(version), int)
        self.assertEqual(version, 1)
        self.assertIs(doc.pop('ok'), error is None)
        self.assertEqual(doc.pop('command'), command)
        body = doc.pop('error' if error else 'result')
        self.assertFalse(doc)
        self.assertIsInstance(body, dict)
        # The nested simulation has its own version and numeric token precision.
        json.loads(json.dumps({k: v for k, v in body.items() if command != 'preview' or k != 'report'}), parse_int=reject)
        if error:
            self.assertEqual(set(body), {'code', 'message'})
            self.assertEqual(body['code'], error)
            self.assertTrue(body['message'])
        return body

    def test_isolated_reader(self):
        root = BINARY.parent
        allowed = {'view.bend', 'wallet/result.bend', 'wallet/results.bend', 'wallet/queries.bend',
                   'wallet/preview-binding.bend', 'wallet/preview-read.bend', 'wallet/saved-read.bend',
                   'wallet/plan.bend', 'wallet/identifier.bend', 'wallet/identity.bend', 'decoding.bend', 'bitcoin/tx.bend',
                   'sol/build.bend', 'sol/intent.bend', 'sol/message.bend', 'sol/address.bend',
                   'address.bend', 'amount.bend', 'amount-word.bend', 'amount-ratio.bend', 'bitcoin/address.bend',
                   'input.bend', 'policy.bend', 'decoding-json.bend', 'preimage.bend'}
        for folder, modules in {
            'wallet': 'abi account allowance allowances base-fees base-saved batch evidence evm-batch evm-budget evm-domain evm-reconcile fee keypath ledger outcome payment reconcile replacement review review-btc scale settlement status vault-plan',
            'bitcoin': 'bip32 psbt sighash',
            'btc': 'address funding intent policy spend',
            'evm': 'address asset deposit encode envelope grant intent policy review review-field swap token uniswap vault wire',
            'hype': 'address amount intent policy',
            'sol': 'asset ata durable policy shape token wire',
            'spend': 'allow ceiling decision facts ledger quote rules second',
        }.items():
            allowed.update(f'{folder}/{name}.bend' for name in modules.split())
        self.check_imports(root / 'view.bend', allowed, {'sol/curve.c', 'sol/curve.js'})
        allowed -= {'view.bend', 'wallet/results.bend'}
        allowed.update({'mcp.bend', 'btc/descriptor.bend', 'btc/path.bend', 'evm/path.bend',
                        'hype/asset.bend', 'sol/checked.bend', 'sol/durable-prepare.bend', 'sol/nonce.bend'})
        for module in ('approval base-oracle base-receipt batch-file build change coins control core cursor delta descriptors '
                       'discover erc20 evm evm-family evm-pay evm-preview evm-reserve evm-speed evm-speed-up '
                       'funding gap hyper hyper-pay mcp-args mcp-preview mcp-request mcp-scope multi multifund multikeys origin prepare '
                       'preview-store profile psbt public quote receipt reserve rpc select snapshot sol-budget '
                       'sol-history sol-net sol-nonce sol-pay sol-preview sol-sync spl spl-pay store swap swap-floor '
                       'swap-pay swap-settlement token-pay tracking units vault vault-pay watch').split():
            allowed.add(f'wallet/{module}.bend')
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['bash', 'release/mcp.sh', tmp], cwd=root, check=True)
            staged = {str(path.relative_to(tmp)) for path in Path(tmp).rglob('*') if path.is_file()}
        native = {'wallet/mcp.c', 'sol/curve.c', 'sol/curve.js'}
        self.assertLessEqual(staged, allowed | native)
        self.check_imports(root / 'mcp.bend', staged, native,
                           {'bend-kit-files', 'bend-kit-process', 'bend-kit-secp256k1'})

    def test_isolated_connect(self):
        root = BINARY.parent
        allowed = {'connect.bend', 'address.bend', 'amount.bend', 'amount-word.bend', 'amount-ratio.bend',
                   'decoding.bend', 'decoding-json.bend', 'input.bend', 'preimage.bend'}
        for folder, modules in {
            'wallet': ('connect connect-answer connect-reply recover-words connect-call connect-crypto connect-plan connect-relay connect-request connect-session '
                       'abi account allowance allowances approval base-fees base-oracle batch change core erc20 evm '
                       'evm-batch evm-budget evm-domain evm-family evm-pay evm-reserve fee identifier identity ledger '
                       'payment plan profile queries result rpc scale snapshot sol-history store token-pay vault-plan watch'),
            'evm': ('address asset deposit encode envelope grant intent path policy review review-field token '
                    'typed typed-json typed-schema vault vote wire'),
            'bitcoin': 'address bip32 sighash tx',
            'btc': 'intent path',
            'hype': 'amount intent',
            'sol': 'address asset build intent message policy shape token wire',
            'spend': 'facts rules',
        }.items():
            allowed.update(f'{folder}/{name}.bend' for name in modules.split())
        native = {'wallet/connect.c', 'wallet/connect.js', 'wallet/recover.c', 'wallet/recover.js'}
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['bash', 'release/connect.sh', tmp], cwd=root, check=True)
            staged = {str(path.relative_to(tmp)) for path in Path(tmp).rglob('*') if path.is_file()}
        self.assertEqual(staged, allowed | native)
        self.check_imports(root / 'connect.bend', allowed, native,
                           {'bend-kit-websocket', 'bend-kit-files', 'bend-kit-process'})

    def check_imports(self, entry, allowed, native, extra=frozenset()):
        root = entry.parent
        todo = [entry]
        seen = set()
        while todo:
            path = todo.pop()
            if path in seen:
                continue
            seen.add(path)
            self.assertIn(str(path.relative_to(root)), allowed)
            for module in re.findall(r'^\s*import\s+(\S+)', path.read_text(), re.MULTILINE):
                if module.startswith('"'):
                    self.assertIn(str((path.parent / module.strip('"')).resolve().relative_to(root)), native)
                    continue
                if module.startswith('.'):
                    todo.append((path.parent / module).resolve())
                else:
                    self.assertIn(module.split('@')[0], {'Base', 'bend-kit-bytes', 'bend-kit-json', 'bend-kit-sqlite',
                                                        'bend-kit-crypto', 'bend-kit-int', 'bend-kit-base58',
                                                        'bend-kit-bech32'} | extra)

    def test_help(self):
        before = self.db.read_bytes()
        proc = view('--help')
        self.assertEqual(proc.returncode, 0, proc)
        doc = json.loads(proc.stdout, object_pairs_hook=unique, parse_float=reject, parse_constant=reject)
        self.assertEqual(doc, {'version': 1, 'ok': True, 'command': 'help', 'result': doc['result']})
        self.assertIn('sigmoid-view --db FILE', doc['result']['usage'])
        self.assertCountEqual(doc['result']['commands'], ['list', 'addresses', 'plan', 'plans', 'payments', 'outcome', 'preview', 'review', 'reconcile', 'balance', 'history', 'utxos', 'status',
                              'evm-show', 'evm-token-show', 'evm-allowances', 'sol-nonce-show', 'sol-show', 'sol-token-show', 'hyper-show', 'tokens'])
        self.assertEqual(self.db.read_bytes(), before)

    def test_addresses(self):
        self.result('addresses', 'unknown', error='not_found')
        with sqlite3.connect(self.db) as db:
            db.execute("INSERT INTO profiles VALUES('alice','eth','sepolia',?,?)", (ETH, PATH))
            db.execute("INSERT INTO profiles VALUES('cold','btc','regtest','first','')")
            db.commit()
            self.result('addresses', 'alice', error='unsupported')
            self.assertEqual(self.result('addresses', 'cold'), {'addresses': []})
            db.execute('CREATE TABLE descriptors(name,receive,change)')
            db.execute("INSERT INTO descriptors VALUES('cold','wsh(sortedmulti(...))','change')")
            db.execute('CREATE TABLE cursors(xpub,external,internal)')
            db.execute("INSERT INTO cursors VALUES('first',1234,7)")
            db.commit()
            expected = [{'index': str(i), 'address': None} for i in reversed(range(1234))]
            self.assertEqual(self.result('addresses', 'cold')['addresses'], expected)

    def test_payments(self):
        self.result('payments', 'absent', error='not_found')
        with sqlite3.connect(self.db) as db:
            db.execute("INSERT INTO profiles VALUES('alice','eth','sepolia',?,?)", (ETH, PATH))
            db.commit()
            self.assertEqual(self.result('payments', 'alice'), {'plans': [], 'rows': []})
            db.executescript("""
                CREATE TABLE evm_plans(id TEXT PRIMARY KEY,name,sender,raw,state,original,kind,refreshed_at);
                CREATE TABLE evm_attempts(plan TEXT PRIMARY KEY,txid);
            """)
            raw = '0x02ea83aa36a7070214825208941111111111111111111111111111111111111111880de0b6b3a764000180c0'
            names = [f'pay{i:03}' for i in range(199)] + [ODD]
            db.executemany("INSERT INTO evm_plans VALUES(?,'alice',?,?,'prepared',?,'original',NULL)",
                           ((name, ETH.lower(), raw, name) for name in names))
            db.executescript("""
                UPDATE evm_plans SET state='pending',refreshed_at=123 WHERE id='pay000';
                UPDATE evm_plans SET original='pay000',kind='speed-up' WHERE id='pay001';
                INSERT INTO evm_plans SELECT 'other','bob',sender,raw,'confirmed at 9',original,kind,456 FROM evm_plans WHERE id='pay001';
                INSERT INTO evm_attempts VALUES('pay000','hash');
            """)
        result = self.result('payments', 'alice')
        self.assertEqual(result['plans'], sorted(names))
        self.assertEqual([r['name'] for r in result['rows']], sorted(names))
        rows = {r['name']: r for r in result['rows']}
        self.assertTrue(all('identity' in row for row in rows.values()))
        self.assertEqual(rows['pay000']['checked_at'], '123')
        self.assertEqual(rows['pay000']['related'], [
            {'name': 'pay001', 'kind': 'speed-up', 'outcome': 'unsent'}])
        for name in ('pay000', 'pay001', 'pay198'):
            self.assertEqual(rows[name], self.result('outcome', name))
        with sqlite3.connect(self.db) as db:
            db.execute("UPDATE evm_plans SET raw=NULL WHERE id=?", (ODD,))
            db.execute("UPDATE evm_plans SET state='unknown' WHERE id='pay001'")
            db.execute("INSERT INTO evm_attempts VALUES('pay002',NULL)")
        rows = self.result('payments', 'alice')['rows']
        self.assertEqual([r['name'] for r in rows if 'error' in r], [ODD, 'pay001', 'pay002'])
        self.assertEqual(rows[1], self.result('outcome', 'pay000'))
        self.db.unlink()
        self.assertNotEqual(view(*self.args, 'payments', 'alice').returncode, 0)

    def test_attempts_are_not_unsigned(self):
        self.result('outcome', 'missing', error='no_plan')
        with sqlite3.connect(self.db) as db:
            db.execute("INSERT INTO profiles VALUES('alice','eth','sepolia',?,?)", (ETH, PATH))
            db.execute('CREATE TABLE evm_plans(id TEXT PRIMARY KEY,name,sender,raw,state,original,kind)')
            db.execute("INSERT INTO evm_plans VALUES('rent','alice',?,'0x01','prepared','rent','original')", (ETH.lower(),))
            db.commit()
            self.assertEqual(self.result('outcome', 'rent')['outcome'], 'unsent')
            db.execute('CREATE TABLE evm_attempts(plan,txid,signed)')
            db.execute("INSERT INTO evm_attempts VALUES('rent',NULL,'bytes')")
            db.commit()
            self.result('outcome', 'rent', error='storage')
            db.execute("UPDATE evm_attempts SET txid='hash'")
            db.commit()
            self.assertEqual(self.result('plans', 'alice')['plans'], [])
            self.assertEqual(self.result('payments', 'alice')['plans'], ['rent'])
            for state, outcome, actions in [('prepared', 'uncertain', []), ('nonce conflict', 'uncertain', []),
                                            ('missing', 'uncertain', ['retry', 'speed_up', 'cancel']),
                                            ('pending', 'submitted', ['speed_up', 'cancel'])]:
                db.execute('UPDATE evm_plans SET state=?', (state,))
                db.commit()
                result = self.result('outcome', 'rent')
                self.assertEqual((result['outcome'], result['actions']), (outcome, actions))
            db.execute("UPDATE evm_plans SET state='unknown'")
            db.commit()
            self.result('outcome', 'rent', error='storage')

    def test_detached_bitcoin(self):
        with sqlite3.connect(self.db) as db:
            db.executescript("""
                INSERT INTO profiles VALUES('alice','btc','signet','address','path');
                CREATE TABLE plans(id,name,network,state,psbt,recipients);
                INSERT INTO plans VALUES('rent','alice','signet','submitted','psbt','outputs');
                CREATE TABLE submissions(plan,txid);
                INSERT INTO submissions VALUES('rent','hash');
                CREATE TABLE tracked(name,txid,inputs,prior,depth,pool,rival,confirmed);
                INSERT INTO tracked VALUES('alice','hash','[]',0,3,0,NULL,0);
            """)
            self.assertEqual(self.result('outcome', 'rent')['detail'], 'Confirmations: 3')
            db.execute('UPDATE tracked SET prior=1, depth=0')
            db.commit()
            detached = self.result('outcome', 'rent')
            self.assertEqual((detached['outcome'], detached['actions']), ('uncertain', []))
            db.execute('UPDATE tracked SET pool=1')
            db.commit()
            self.assertEqual(self.result('outcome', 'rent')['outcome'], 'submitted')
            recipient = TransactionOutput(10000, Script(b'\x00\x14' + bytes(20)))
            change = TransactionOutput(20000, Script(b'\x00\x14' + bytes([1]) * 20))
            db.execute('UPDATE plans SET recipients=?', (recipient.serialize().hex(),))
            db.execute('CREATE TABLE checked(plan,raw)')
            for sequence, outputs, actions in [(0xfffffffd, [recipient], []),
                                               (0xffffffff, [recipient, change], []),
                                               (0xfffffffd, [recipient, change], ['bump'])]:
                tx = Transaction(vin=[TransactionInput(bytes(32), 0, sequence=sequence)], vout=outputs)
                db.execute('DELETE FROM checked')
                db.execute("INSERT INTO checked VALUES('rent',?)", (tx.serialize().hex(),))
                db.commit()
                self.assertEqual(self.result('outcome', 'rent')['actions'], actions)
            db.execute("UPDATE tracked SET pool=0,rival='other',confirmed=1")
            db.commit()
            loser = self.result('outcome', 'rent')
            self.assertEqual(loser['outcome'], 'replaced')
            self.assertIn('other', loser['detail'])

    def test_preview(self):
        self.result('preview', 'unknown', error='no_plan')
        plan = 'a' * 64
        with sqlite3.connect(self.db) as db:
            db.execute("INSERT INTO profiles VALUES('alice','eth','sepolia',?,?)", (ETH, PATH))
            db.execute('CREATE TABLE evm_plans(id TEXT PRIMARY KEY,name,sender,raw,state)')
            for name in (plan, 'other'):
                db.execute("INSERT INTO evm_plans VALUES(?,'alice',?,'0x01','prepared')", (name, ETH.lower()))
            db.commit()
            identity = self.result('plan', plan)['identity']
            empty = dict(identity=identity, binding='none', at=None, report=None, synced=None, observation='none')
            self.assertEqual(self.result('preview', plan), empty)
            db.execute('CREATE TABLE previews(plan TEXT PRIMARY KEY, identity TEXT, at INTEGER, report TEXT)')
            report = dict(version=1, plan=plan, status='unavailable', reason='No reply.', point=None,
                          changes=[], missing=[], fee=dict(max='1'))
            text = json.dumps(report)
            db.execute('INSERT INTO previews VALUES(?,?,123,?)', (plan, identity, text))
            db.commit()
            self.assertEqual(self.result('preview', plan),
                             dict(empty, binding='current', report=report, at='123', observation='unknown'))
            db.execute("INSERT INTO previews SELECT 'other',identity,at,report FROM previews")
            db.commit()
            other = self.result('plan', 'other')['identity']
            self.assertEqual(self.result('preview', 'other'), dict(empty, identity=other, binding='mismatch'))
            for corrupt in (None, b'{}', '{', '{}', text + '\\0', text + ' ' * 8192, text + ',\"extra\":true',
                            text.replace(plan, 'other'), text.replace('unavailable', 'complete'),
                            text.replace('\"version\": 1', '\"version\": 1,\"plan\":\"other\"')):
                with self.subTest(corrupt=str(corrupt)[:40]):
                    db.execute('UPDATE previews SET report=? WHERE plan=?', (corrupt, plan))
                    db.commit()
                    self.assertEqual(self.result('preview', plan), dict(empty, binding='mismatch'))
            db.execute('UPDATE previews SET report=? WHERE plan=?', (text, plan))
            db.execute("UPDATE evm_plans SET raw='0x02' WHERE id=?", (plan,))
            db.commit()
            changed = self.result('plan', plan)['identity']
            self.assertNotEqual(identity, changed)
            self.assertEqual(self.result('preview', plan), dict(empty, identity=changed, binding='mismatch'))

    def test_profiles(self):
        self.assertEqual(self.result('list'), {'profiles': []})
        self.assertEqual(wallet(*self.args, 'create', 'alice', 'eth', '--network', 'sepolia', ETH,
                                '--path', PATH).stdout, f'v1:eth:sepolia:{ETH}:{PATH}\n'.encode())
        self.assertEqual(wallet(*self.args, 'select', 'alice', 'eth', '--network', 'sepolia').returncode, 0)
        self.assertEqual(wallet(*self.args, 'list').stdout, f'* alice v1:eth:sepolia:{ETH}:{PATH}\n'.encode())
        self.assertEqual(self.result('list')['profiles'], [dict(name='alice', chain='eth', network='sepolia',
                         asset='evm:11155111:native', address=ETH, path=PATH, selected=True)])
        self.result('evm-show', 'alice', error='no_snapshot')
        self.assertEqual(self.result('tokens', 'alice'), {'tokens': []})
        self.result('tokens', 'absent', error='not_found')
        with sqlite3.connect(self.db) as db:
            db.execute('UPDATE profiles SET name=?', (ODD,))
        self.assertEqual(self.result('list')['profiles'][0]['name'], ODD)

    def test_missing_wallet_data(self):
        with sqlite3.connect(self.db) as db:
            db.executemany('INSERT INTO profiles VALUES(?,?,?,?,?)', [
                ('btc', 'btc', 'regtest', 'a', 'p'), ('eth', 'eth', 'sepolia', ETH, PATH),
                ('sol', 'sol', 'devnet', 'b', 'p'), ('hype', 'hype', 'testnet', ETH, PATH)])

        def refused(message, *args):
            proc = wallet(*self.args, *args)
            self.assertNotEqual(proc.returncode, 0, (args, proc))
            self.assertEqual(proc.stdout, b'')
            self.assertEqual(proc.stderr, (message + '\n').encode(), args)

        for args, code, message in [
            (('balance', 'absent'), 'not_found', 'No public profile named absent'),
            (('balance', 'btc'), 'no_snapshot', 'No synced snapshot for btc. Run sync first'),
            (('history', 'btc'), 'no_snapshot', 'No synced snapshot for btc. Run sync first'),
            (('utxos', 'btc'), 'no_snapshot', 'No synced snapshot for btc. Run sync first'),
            (('status', 'btc', 'tx'), 'no_snapshot', 'No synced snapshot for btc. Run sync first'),
            (('evm-show', 'eth'), 'no_snapshot', 'No synced snapshot for eth. Run evm-sync first'),
            (('evm-show', 'hype'), 'no_snapshot', 'No synced snapshot for hype. Run evm-sync first'),
            (('sol-show', 'sol'), 'no_snapshot', 'No synced snapshot for sol. Run sol-sync first'),
            (('hyper-show', 'hype'), 'no_snapshot', 'No synced snapshot for hype. Run hyper-sync first'),
            (('evm-token-show', 'eth', 'coin'), 'no_snapshot', 'No synced snapshot for eth. Run evm-token first'),
            (('sol-token-show', 'sol', 'coin'), 'no_snapshot', 'No synced snapshot for sol. Run sol-token first'),
        ]:
            self.assertEqual(self.result(*args, error=code)['message'], message)
            refused(message, *args)
        refused('No synced snapshot for eth. Run evm-sync first',
                'evm-prepare', 'eth', '8545', 'pay', ETH, '0x1', '0x1', '0x2', '0xffff')
        refused('No synced snapshot for sol. Run sol-sync first',
                'sol-prepare', 'sol', '8899', 'pay', 'addr', '1', '5000', 'block')
        self.assertEqual(self.result('plan', 'pay', error='no_plan')['message'], 'No plan named pay')
        refused('No plan named pay', 'export-psbt', 'pay')
        for family in ('evm', 'sol', 'hyper'):
            for action in ('submit', 'status'):
                refused('No plan named pay', f'{family}-{action}', 'pay', '8545')
        with sqlite3.connect(self.db) as db:
            db.executescript("CREATE TABLE checkpoints(name,tip); CREATE TABLE plans(id);")
        refused('No synced snapshot for btc. Run sync first', 'balance', 'btc')
        self.result('balance', 'btc', error='no_snapshot')
        refused('No plan named pay', 'export-psbt', 'pay')
        self.result('plan', 'pay', error='no_plan')

    def test_reject_before_storage(self):
        for cmd in ('prepare', 'evm-submit', 'select', 'receive', 'import', 'btc', 'sol-sync', 'hyper-status'):
            self.result(cmd, 'alice', error='unsupported')
        for secret in (PHRASE, 'xprv' + 'a'*107, 'tprv' + 'b'*107):
            self.assertNotIn(secret, str(self.result('balance', secret, error='usage')))
            self.assertNotIn(secret, str(self.result('evm-token-show', 'alice', secret, error='usage')))
        self.result('list', 'extra', error='usage')
        self.db.unlink()
        proc = view(*self.args, 'create', 'alice', 'eth', '--network', 'sepolia', ETH, '--path', PATH)
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(json.loads(proc.stdout)['error']['code'], 'unsupported')
        self.assertFalse(self.db.exists())

    def test_storage_error(self):
        with sqlite3.connect(self.db) as db:
            db.execute('PRAGMA writable_schema=ON')
            db.execute("INSERT INTO sqlite_master(type,name,tbl_name,rootpage,sql) VALUES('table',?,?,0,'bad sql')", (ODD, ODD))
        self.assertIn(ODD, self.result('list', error='storage')['message'])

    def test_bitcoin(self):
        with sqlite3.connect(self.db) as db:
            db.executescript('''
                INSERT INTO profiles VALUES('alice','btc','signet','address','path');
                CREATE TABLE checkpoints(name,tip);
                INSERT INTO checkpoints VALUES('alice','tip');
                CREATE TABLE ledger(name,txid,vout,sats,address,depth,status,spender);
                INSERT INTO ledger VALUES('alice','a',0,15,'addr',4,'confirmed',NULL),
                    ('alice','b',1,20,'addr',3,'confirmed',NULL),('alice','c',2,7,'addr',2,'spent','d');
                CREATE TABLE reservations(network,txid,vout,plan);
                INSERT INTO reservations VALUES('signet','b',1,'plan');
                CREATE TABLE tracked(name,txid,inputs,prior,depth,pool,rival,confirmed);
                INSERT INTO tracked VALUES('alice','a','[]',0,4,0,NULL,0);
                INSERT INTO tracked VALUES('alice','f','[]',0,0,0,'d',1),('alice','g','[]',0,0,1,NULL,0);
            ''')
        balance = self.result('balance', 'alice')
        self.assertEqual(balance, dict(name='alice', chain='btc', network='signet', asset='btc:signet',
                                      observation={'hash': 'tip'}, refreshed_at=None, complete=True, reason=None, spendable='15'))
        with sqlite3.connect(self.db) as db:
            db.executescript("CREATE TABLE frozen(name,point); INSERT INTO frozen VALUES('alice','a:0');")
        self.assertEqual(self.result('balance', 'alice')['spendable'], '0')
        history = self.result('history', 'alice')
        self.assertEqual(history['unsettled'], [
            dict(txid='f', state='conflicted', depth='0', in_pool=False, rival='d'),
            dict(txid='g', state='pending', depth='0', in_pool=True, rival=None)])
        outputs = history['outputs']
        self.assertEqual([row['state'] for row in outputs], ['frozen', 'reserved', 'spent'])
        self.assertIsNone(outputs[0]['spender'])
        self.assertEqual(outputs[2]['spender'], 'd')
        self.assertEqual(self.result('utxos', 'alice')['outputs'], outputs[:2])
        self.assertEqual(self.result('status', 'alice', 'a')['state'], 'mined')
        self.result('status', 'alice', 'unknown', error='not_found')
        self.assertEqual(wallet(*self.args, 'balance', 'alice').stdout, b'Snapshot: tip\nSpendable: 0 sat\n')
        self.assertEqual(wallet(*self.args, 'status', 'alice', 'a').stdout, b'Snapshot: tip\na mined 4\n')
        with sqlite3.connect(self.db) as db:
            db.execute('DROP TABLE tracked')
        self.assertEqual(self.result('history', 'alice')['outputs'], outputs)

    def test_saved_allowances(self):
        with sqlite3.connect(self.db) as db:
            db.executescript(f'''
                INSERT INTO profiles VALUES('alice','eth','sepolia','{ETH}','p');
                CREATE TABLE evm_accounts(name,genesis,tip);
                INSERT INTO evm_accounts VALUES('alice','root','tip');
                CREATE TABLE erc20(name,id,domain,genesis,contract);
                INSERT INTO erc20 VALUES('alice','usd','eth:sepolia','root','0x{'ab'*20}');
                CREATE TABLE erc20_allowances(name,id,domain,genesis,contract,owner,spender,units,block,refreshed_at);
                INSERT INTO erc20_allowances VALUES('alice','usd','eth:sepolia','root','0x{'ab'*20}',
                    '{ETH.lower()}','0x{'cd'*20}','{2**256-2}','old',123);
            ''')
        saved = self.result('evm-allowances', 'alice')
        row, = saved['allowances']
        self.assertEqual(row['amount'], str(2**256-2))
        self.assertIs(row['unlimited'], False)
        self.assertIs(row['stale'], True)
        self.assertEqual(row['refreshed_at'], '123')
        before = self.db.read_bytes()
        self.assertEqual(json.loads(wallet(*self.args, 'evm-allowances', 'alice').stdout)['result'], saved)
        self.assertEqual(self.db.read_bytes(), before)
        for field in ('contract', 'domain', 'owner', 'genesis'):
            with sqlite3.connect(self.db) as db:
                value, = db.execute(f'SELECT {field} FROM erc20_allowances').fetchone()
                db.execute(f"UPDATE erc20_allowances SET {field}='different'")
            self.result('evm-allowances', 'alice', error='storage')
            with sqlite3.connect(self.db) as db:
                db.execute(f'UPDATE erc20_allowances SET {field}=?', (value,))

    def test_accounts(self):
        with sqlite3.connect(self.db) as db:
            db.executescript(f'''
                INSERT INTO profiles VALUES('alice','eth','sepolia','a','p'),('bob','sol','devnet','b','p'),('cat','hype','testnet','c','p');
                CREATE TABLE evm_accounts(name,genesis,tip,balance,nonce,base,coverage);
                INSERT INTO evm_accounts VALUES('alice','root','tip','{BIG}','7','8','incomplete');
                CREATE TABLE evm_blocks(name,height,hash);
                INSERT INTO evm_blocks VALUES('alice',{BIG},'tip');
                CREATE TABLE evm_transfers(name,height,idx,txid,sender,recipient,wei);
                INSERT INTO evm_transfers VALUES('alice',{BIG},1,'hash','a',NULL,'{BIG}');
                CREATE TABLE erc20(name,id,domain,genesis,contract,scale,units,block);
                INSERT INTO erc20 VALUES('alice','coin','eth:sepolia','root','0x{'ab'*20}','-','{BIG}','older');
                CREATE TABLE sol_accounts(name,balance,hash,expiry,coverage);
                INSERT INTO sol_accounts VALUES('bob','{BIG}','block','{BIG}','complete');
                CREATE TABLE sol_history(name,idx,signature,slot,status);
                INSERT INTO sol_history VALUES('bob',1,'sig',{BIG},'ok');
                CREATE TABLE spl(name,id,network,mint,account,scale,units);
                INSERT INTO spl VALUES('bob','coin','devnet','MINT','acct','6','{BIG}');
                CREATE TABLE hyper_snapshots(name,token,idx,units,escrow,coverage);
                INSERT INTO hyper_snapshots VALUES('cat','HYPE:0x7317beb7cceed72ef0b346074cc8e7ab','1','{BIG}','6000','incomplete');
                CREATE TABLE hyper_history(name,time,hash,sender,destination,amount);
                INSERT INTO hyper_history VALUES('cat',{BIG},'tx','a','b','90071992.54740993');
            ''')
        evm = self.result('evm-show', 'alice')
        self.assertEqual(evm['observation'], {'height': BIG, 'hash': 'tip'})
        self.assertEqual(evm['balance'], BIG)
        self.assertIs(evm['complete'], False)
        self.assertEqual(evm['reason'], 'Genesis not reached')
        self.assertEqual(evm['history'][0]['wei'], BIG)
        self.assertIsNone(evm['history'][0]['recipient'])
        self.assertEqual(self.result('evm-allowances', 'alice')['allowances'], [])
        self.result('evm-allowances', 'bob', error='not_found')
        self.result('evm-allowances', 'missing', error='not_found')
        erc = self.result('evm-token-show', 'alice', 'coin')
        self.assertEqual(erc['asset'], 'evm:11155111:erc20:'+'ab'*20)
        self.assertEqual(erc['observation'], {'hash': 'older'})
        self.assertIsNone(erc['decimals'])
        self.assertEqual(erc['balance'], BIG)
        sol = self.result('sol-show', 'bob')
        self.assertEqual(sol['asset'], 'sol:devnet:native')
        self.assertEqual(sol['history'][0]['slot'], BIG)
        self.assertIsNone(sol['slot'])
        self.assertIs(sol['complete'], True)
        self.assertIsNone(sol['reason'])
        spl = self.result('sol-token-show', 'bob', 'coin')
        self.assertEqual(spl['asset'], 'sol:devnet:spl:MINT')
        self.assertIsNone(spl['observation'])
        self.assertIsNone(spl['slot'])
        self.assertEqual(spl['balance'], BIG)
        self.assertEqual(self.result('tokens', 'bob'), {'tokens': [spl]})
        with sqlite3.connect(self.db) as db:
            db.execute("INSERT INTO erc20 VALUES('alice','another','eth:sepolia','root',?,'18',?,'tip')",
                       ('0x' + 'cd'*20, str(2**255)))
        another = self.result('evm-token-show', 'alice', 'another')
        self.assertEqual(self.result('tokens', 'alice'), {'tokens': [another, erc]})
        self.assertEqual(self.result('tokens', 'cat'), {'tokens': []})
        hyper = self.result('hyper-show', 'cat')
        self.assertEqual(hyper['asset'], 'hype:testnet:spot:7317beb7cceed72ef0b346074cc8e7ab')
        self.assertEqual(hyper['available'], BIG)
        self.assertEqual(hyper['escrow'], '6000')
        self.assertEqual(hyper['history'][0]['amount'], BIG)
        self.assertEqual(hyper['history'][0]['time'], BIG)
        self.assertIsNone(hyper['observation'])
        self.assertIs(hyper['complete'], False)
        self.assertTrue(hyper['reason'])
        for snapshot in (evm, erc, sol, spl, hyper):
            self.assertIsNone(snapshot['refreshed_at'])
