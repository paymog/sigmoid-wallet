"""Build a disposable signer that checks volatile buffers before release."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from unittest.mock import patch

import check


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp) / 'signer'
    source = Path(__file__).resolve().parent
    for pattern in ('*.bend', '*/*.bend', '*/*.c', '*/*.js'):
        for path in source.glob(pattern):
            target = root / path.relative_to(source)
            target.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(path, target)
    for name in ('hidden', 'wallet'):
        path = root / 'effs' / (name + '.c')
        text = path.read_text()
        end = text.index('\n}', text.index('static void ' + name + '_clear('))
        start = text.index('\n', text.index('static void ' + name + '_clear('))
        pointer = 'buf' if name == 'hidden' else 'p'
        path.write_text(text[:start] + '\n  size_t size = n;' + text[start:end] + f'''
  for (size_t j = 0; j < size; j++) if (((volatile unsigned char *){pointer})[j]) abort();
  fprintf(stderr, "cleared {name} %zu\\n", size);''' + text[end:])
    check.BINARY = root / 'instrumented'
    subprocess.run(['bend', 'sigmoid.bend', '-o', check.BINARY], cwd=root, check=True, timeout=300)
    args = ['eth', 'address', '--network', 'mainnet']
    sol = ['sol', 'address', '--network', 'devnet']
    for phrase, password, success in [(check.PHRASE, 'synthetic', True), ('invalid words', '', False),
                                      (check.PHRASE, '\x03', False), ('x' * 513, '', False)]:
        result = check.command(sol, phrase=phrase, passphrase=password)
        assert (result.returncode == 0) == success
        assert result.stderr.count(b'cleared hidden 513\n') == 2
        if success:
            assert result.stderr.count(b'cleared wallet 32\n') >= 2
            assert b'cleared wallet 64\n' in result.stderr
        else:
            assert not result.stdout
    with patch.dict(os.environ, BEND_LIBSECP256K1='/nonexistent'):
        result = check.command(args)
        assert result.returncode and not result.stdout
        assert result.stderr.count(b'cleared wallet 32\n') >= 2
    result = check.command(['create', '24'], confirm=lambda _: 'wrong')
    assert result.returncode and b'cleared hidden 512\n' in result.stderr
    result = subprocess.run([check.BINARY, 'create', '12'], start_new_session=True, capture_output=True)
    assert result.returncode and b'cleared hidden 512\n' in result.stderr
