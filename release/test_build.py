from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

from release.build import fetch
from release.reproduce import compare


class Inputs(unittest.TestCase):
    def test_reproduction(self):
        with tempfile.TemporaryDirectory() as root:
            first, second = Path(root) / 'first', Path(root) / 'second'
            for tree in first, second:
                tree.mkdir()
                (tree / 'capabilities.json').write_bytes(b'{}')
                for name in ('sigmoid', 'sigmoid-wallet', 'sigmoid-view'):
                    data = name.encode()
                    (tree / name).write_bytes(data)
                    (tree / (name + '.json')).write_text('{"sha256":"' + sha256(data).hexdigest() + '"}')
            compare(first, second)
            (second / 'capabilities.json').write_bytes(b'changed')
            with self.assertRaisesRegex(ValueError, 'capabilities.json differs'):
                compare(first, second)
            (second / 'capabilities.json').write_bytes(b'{}')
            for name in ('sigmoid', 'sigmoid-wallet', 'sigmoid-view'):
                path = second / name
                path.write_bytes(name.encode() + b'!')
                with self.assertRaisesRegex(ValueError, f'{name} differs at byte {len(name)}'):
                    compare(first, second)
                path.write_bytes(name.encode())
            (second / 'sigmoid.json').write_text('{}')
            with self.assertRaisesRegex(ValueError, 'sigmoid.json differs'):
                compare(first, second)

    def test_modified_file(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / 'input'
            digest = sha256(b'original').hexdigest()
            path.write_bytes(b'original')
            self.assertEqual(fetch(path.as_uri(), digest), b'original')
            path.write_bytes(b'changed')
            with self.assertRaisesRegex(ValueError, 'SHA-256 mismatch'):
                fetch(path.as_uri(), digest)
