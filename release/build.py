"""Build the current commit on Linux x86-64, without a host Bend cache."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

IMAGE = 'silkeh/clang@sha256:f1d693e7af5ee954370e1f3605830d8cabc05f9731226fc99aa5e26127797c11'
BEND = 'https://github.com/bendlang/bend/releases/download/v2.0.40/bend-2.0.40-linux-x64.tar.gz'
BEND_SHA = 'c9ff8d67bd903fb6ad9a26b43d8a62c01021de82a44d55ce4a3dcd4732113d6b'
FLAGS = ['-std=c11', '-O3', '-march=x86-64', '-Wl,--build-id=none', '-pthread', '-lm', '-ldl']
TARGETS = {'sigmoid': 'sigmoid', 'sigmoid-wallet': 'wallet', 'sigmoid-view': 'view', 'sigmoid-mcp': 'mcp',
           'sigmoid-connect': 'connect'}


def fetch(url, expected):
    data = subprocess.check_output(['curl', '-fsSL', '--retry', '3', '--max-time', '120', url])
    if sha256(data).hexdigest() != expected:
        raise ValueError('SHA-256 mismatch: ' + url)
    return data


def inputs(root, packages):
    (root / 'bend.tar.gz').write_bytes(fetch(BEND, BEND_SHA))
    lib = root / 'lib'
    (lib / 'names').mkdir(parents=True)

    def download(item):
        name, digest = item
        package = '0x' + digest[:32]
        base = 'https://hub.bend-lang.com/' + package + '/'
        manifest = fetch(base + 'manifest', digest)
        (lib / 'names' / name).write_text(package + '\n')
        for line in manifest.decode().splitlines():
            checksum, filename = line.split(' ', 1)
            path = lib / package / filename
            if not path.resolve().is_relative_to(lib / package):
                raise ValueError('Invalid package path')
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(fetch(base + filename, checksum))

    with ThreadPoolExecutor(8) as pool:
        list(pool.map(download, packages.items()))


def build(out):
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
    subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--', 'release'], check=True)
    packages = dict(line.split() for line in Path('release/packages.lock').read_text().splitlines())
    out.mkdir()
    (out / 'capabilities.json').write_bytes(subprocess.check_output(['git', 'show', revision + ':capabilities.json']))
    with TemporaryDirectory() as work:
        root = Path(work).resolve()
        deps = root / 'inputs'
        deps.mkdir()
        inputs(deps, packages)
        src = root / 'source'
        src.mkdir()
        subprocess.run(['tar', 'xf', '-', '-C', src], check=True,
                       input=subprocess.check_output(['git', 'archive', revision, '*.bend', '*.c', '*.js']))
        for binary, entry in TARGETS.items():
            tree = src
            if entry != 'sigmoid':
                tree = root / entry
                tree.mkdir()
                allowlist = 'public.sh' if entry == 'wallet' else entry + '.sh'
                subprocess.run(['bash', (Path('release') / allowlist).resolve(), tree], cwd=src, check=True)
            subprocess.run(['docker', 'run', '--platform', 'linux/amd64', '--rm', '--network=none',
                            '--user', f'{os.getuid()}:{os.getgid()}', '-e', 'HOME=/tmp', '-e', 'BEND_LIB=/inputs/lib',
                            '-e', 'LC_ALL=C', '-e', 'TZ=UTC', '-e', 'SOURCE_DATE_EPOCH=0',
                            '-v', f'{deps}:/inputs:ro', '-v', f'{tree}:/src:ro', '-v', f'{out}:/out',
                            '-w', '/src', IMAGE, 'bash', '-ec', '''
                mkdir /tmp/.bend
                tar xzf /inputs/bend.tar.gz --strip-components=1 -C /tmp/.bend
                /tmp/.bend/bin/bend "$1.bend" -o /tmp/main.c
                clang /tmp/main.c -o "/out/$2" "${@:3}"
                "/out/$2" --help >/dev/null
            ''', 'build', entry, binary, *FLAGS], check=True)
            manifest = dict(binary=binary, revision=revision, target='linux-x86_64', toolchain=IMAGE,
                            flags=FLAGS, bend=BEND, bend_sha256=BEND_SHA, packages=packages,
                            sha256=sha256((out / binary).read_bytes()).hexdigest())
            (out / (binary + '.json')).write_text(json.dumps(manifest, indent=2, sort_keys=True) + '\n')


if __name__ == '__main__':
    build(Path(sys.argv[1]).resolve())
