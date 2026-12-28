import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from broadcast_check import isolated


class Isolation(unittest.TestCase):
    def test_connect_has_no_signer_input(self):
        binary = Path(__file__).resolve().with_name('sigmoid-connect')
        with TemporaryDirectory() as tmp:
            store = Path(tmp) / 'sessions'
            phrase = b'abandon ' * 11 + b'about'
            for args in (['sign'], ['prepare', '1', '1', tmp, '--mnemonic', 'sign', 'out'],
                         ['--relay', 'ws://127.0.0.1:1', 'vote', '1', '1', '--mnemonic'],
                         ['--relay', 'ws://127.0.0.1:1', 'answer', '1', '1', 'evm-submit'],
                         ['--relay', 'ws://127.0.0.1:1', 'pair']):
                proc = subprocess.run([binary, store, *args], input=phrase, capture_output=True, timeout=5,
                                      env=dict(os.environ, SIGMOID_MNEMONIC=phrase.decode()))
                self.assertGreater(proc.returncode, 0)
                self.assertNotIn(phrase, proc.stdout + proc.stderr + store.read_bytes())

    @patch.dict(os.environ, SIGMOID_TEST_PORT='18443')
    def test_refuse_foreign_node_and_paths_before_rpc(self):
        with TemporaryDirectory(prefix='sigmoid-core.') as tmp:
            root = Path(tmp)
            db = root / 'public.db'
            db.touch()
            cookie = root / 'regtest' / '.cookie'
            cookie.parent.mkdir()
            cookie.touch()
            with self.assertRaises(ValueError):
                isolated(root, '18444', db, cookie)
            with self.assertRaises(ValueError):
                isolated(root, '18443', __file__, cookie)
            cookie.unlink()
            cookie.symlink_to(Path(__file__).resolve())
            with self.assertRaises(ValueError):
                isolated(root, '18443', db, cookie)
