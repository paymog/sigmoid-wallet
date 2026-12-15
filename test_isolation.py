import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from broadcast_check import isolated


class Isolation(unittest.TestCase):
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
