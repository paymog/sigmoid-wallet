from hashlib import sha256
import json
from pathlib import Path
import sys

from release.build import build


def compare(first, second):
    if (first / 'capabilities.json').read_bytes() != (second / 'capabilities.json').read_bytes():
        raise ValueError('capabilities.json differs between builds')
    for binary in ('sigmoid', 'sigmoid-wallet'):
        for name in (binary, binary + '.json'):
            a = (first / name).read_bytes()
            b = (second / name).read_bytes()
            digest = sha256(a).hexdigest()
            if a != b:
                offset = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                raise ValueError(f'{name} differs at byte {offset}: first {len(a)} bytes {digest}, '
                                 f'second {len(b)} bytes {sha256(b).hexdigest()}')
            if name == binary and json.loads((first / (binary + '.json')).read_bytes())['sha256'] != digest:
                raise ValueError(f'{binary} does not match its manifest')
            print(digest, name)


if __name__ == '__main__':
    root = Path(sys.argv[1]).resolve()
    root.mkdir()
    first, second = root / 'first', root / 'second'
    build(first)
    build(second)
    compare(first, second)
