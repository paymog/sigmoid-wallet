from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

from release.build import fetch


class Inputs(unittest.TestCase):
    def test_modified_file(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / 'input'
            digest = sha256(b'original').hexdigest()
            path.write_bytes(b'original')
            self.assertEqual(fetch(path.as_uri(), digest), b'original')
            path.write_bytes(b'changed')
            with self.assertRaisesRegex(ValueError, 'SHA-256 mismatch'):
                fetch(path.as_uri(), digest)
