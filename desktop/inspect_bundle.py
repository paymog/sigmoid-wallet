"""Check what a built Sigmoid.app contains and what its two programs can load."""
from pathlib import Path
import plistlib
import subprocess
import sys

PROGRAMS = {'sigmoid-desktop', 'sigmoid-view'}
FILES = {'Contents/Info.plist', 'Contents/_CodeSignature/CodeResources',
         *(f'Contents/MacOS/{name}' for name in PROGRAMS)}
# These would let the app show web content or take commands from another program.
FRAMEWORKS = ('WebKit', 'JavaScriptCore')
HOOKS = ('CFBundleURLTypes', 'CFBundleDocumentTypes', 'NSServices', 'NSAppleScriptEnabled')
DEBUG = (b'GPUI_KIT_DRIVER',)
NETWORK = {'_socket', '_connect', '_listen', '_getaddrinfo'}
# Words that only the signer needs.
SIGNER = (b'BEND_LIBSECP256K1', b'mnemonic', b'Recovery phrase')


def require(ok, error):
    if not ok:
        raise SystemExit(f'inspect_bundle: {error}')


def inspect(app):
    found = {str(p.relative_to(app)) for p in app.rglob('*') if not p.is_dir() or p.is_symlink()}
    require(found == FILES, f'unexpected or missing files: {sorted(found ^ FILES)}')
    info = plistlib.loads((app / 'Contents/Info.plist').read_bytes())
    require(not set(HOOKS) & info.keys(), 'the app registers an external entry point')
    for name in PROGRAMS:
        path = app / 'Contents/MacOS' / name
        require(not path.is_symlink(), f'{name} is a link')
        libraries = subprocess.run(['otool', '-L', path], check=True, capture_output=True, text=True).stdout
        require(not any(f'/{f}.framework' in libraries for f in FRAMEWORKS), f'{name} links a browser engine')
        code = path.read_bytes()
        for word in SIGNER + DEBUG:
            require(word not in code, f'{name} contains {word.decode()}')
    imports = subprocess.run(['nm', '-u', app / 'Contents/MacOS/sigmoid-desktop'],
                             check=True, capture_output=True, text=True).stdout.split()
    require(imports and not NETWORK & set(imports), 'the app imports network functions')
    subprocess.run(['codesign', '--verify', '--deep', '--strict', app], check=True)


if __name__ == '__main__':
    inspect(Path(sys.argv[1]))
    print('Bundle contains only the watch-only app and its reader')
