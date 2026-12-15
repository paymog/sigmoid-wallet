from pathlib import Path
import sqlite3
import tempfile
import unittest

from check import PHRASE
from test_wallet import wallet

ETH = '0x9858EfFD232B4033E47d90003D41EC34EcaEda94'
PATH = "m/44'/60'/0'/0/0"
SOL = "v1:sol:devnet:HAgk14JpMQLgt6rVgv7cBQFJWFto5Dqxi472uT3DKpqk:m/44'/501'/0'/0'"


class Profiles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name) / 'public.db'
        self.args = ('--db', str(self.db))
        self.eth = self.ok('create', 'first', 'eth', '--network', 'sepolia', ETH, '--path', PATH)
        self.assertEqual(self.eth, f'v1:eth:sepolia:{ETH}:{PATH}')

    def ok(self, *args):
        result = wallet(*self.args, *args)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.decode().strip()

    def reject(self, *args):
        result = wallet(*self.args, *args)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(result.stdout)

    def test_restart_and_selection(self):
        self.assertEqual(self.ok('import', 'second', SOL), SOL)
        self.assertEqual(self.ok('select', 'first', 'eth', '--network', 'sepolia'), ETH)
        self.reject('select', 'first', 'eth', '--network', 'mainnet')
        self.reject('select', 'first', 'sol', '--network', 'devnet')
        self.assertEqual(self.ok('list'), f'* first {self.eth}\n- second {SOL}')
        self.ok('select', 'second', 'sol', '--network', 'devnet')
        self.assertEqual(self.ok('list'), f'* first {self.eth}\n* second {SOL}')

    def test_private_and_invalid_imports(self):
        self.reject('import', 'first', SOL)
        for record in (PHRASE, self.eth.replace(ETH, '0x' + 'aa' * 32), self.eth.replace(PATH, 'xprv' + 'a' * 108),
                       SOL.replace('v1:', 'v2:'), SOL.replace("501'", "60'"), SOL + ':secret'):
            self.reject('import', 'bad', record)
        self.assertEqual(self.ok('list'), f'- first {self.eth}')
        self.assertNotIn(PHRASE.encode(), self.db.read_bytes())

    def test_write_failure_preserves_previous_selection(self):
        self.ok('select', 'first', 'eth', '--network', 'sepolia')
        self.ok('import', 'second', self.eth.replace(ETH, '0x' + '12' * 20))
        before = self.ok('list')
        with sqlite3.connect(self.db) as db:
            db.execute("CREATE TRIGGER interrupt AFTER INSERT ON selected BEGIN SELECT RAISE(FAIL,'interrupted'); END")
        self.reject('select', 'second', 'eth', '--network', 'sepolia')
        self.assertEqual(self.ok('list'), before)
        with sqlite3.connect(self.db) as db:
            db.execute('PRAGMA user_version = 99')
        self.reject('list')
