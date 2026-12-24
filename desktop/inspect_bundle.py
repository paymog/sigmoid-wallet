"""Check the programs and permissions in Sigmoid.app."""
import hashlib
import json
from pathlib import Path
import plistlib
import sqlite3
import subprocess
import sys
import tempfile

# The reader and wallet use Homebrew OpenSSL. The desktop process does not.
HELPER = {'com.apple.security.cs.disable-library-validation': True}
PROGRAMS = {'sigmoid-desktop': {}, 'sigmoid-view': HELPER, 'sigmoid-wallet': HELPER}
FILES = {'Contents/Info.plist', 'Contents/_CodeSignature/CodeResources',
         *(f'Contents/MacOS/{name}' for name in PROGRAMS)}
# These would let the app show web content or take commands from another program.
FRAMEWORKS = ('WebKit', 'JavaScriptCore')
HOOKS = ('CFBundleURLTypes', 'CFBundleDocumentTypes', 'NSServices', 'NSAppleScriptEnabled')
DEBUG = (b'GPUI_KIT_DRIVER',)
NETWORK = {'_socket', '_connect', '_listen', '_getaddrinfo'}
# Words that only the signer needs.
SIGNER = (b'mnemonic', b'Recovery phrase', b'secp256k1_ecdsa_sign_recoverable')


def require(ok, error):
    if not ok:
        raise SystemExit(f'inspect_bundle: {error}')


def check_identity(reader):
    address = '0x' + '11' * 20
    raw = '0x02ea83aa36a707021482520894' + '11' * 20 + '880de0b6b3a764000180c0'
    fields = ('eth', 'sepolia', address, 'rent')
    frame = 'sigmoid:1:' + ''.join(''.join('+' + c for c in s) + ';' for s in fields)
    expected = hashlib.sha256((frame + raw).encode()).hexdigest()
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / 'public.db'
        with sqlite3.connect(file) as db:
            db.executescript('''PRAGMA user_version=1;
                CREATE TABLE profiles(name,chain,network,address,path);
                CREATE TABLE evm_plans(id,name,sender,raw,state);''')
            db.execute("INSERT INTO profiles VALUES('alice','eth','sepolia',?,?)", (address, "m/44'/60'/0'/0/0"))
            db.execute("INSERT INTO evm_plans VALUES('rent','alice',?,?,'prepared')", (address, raw))
        for command in ('plan', 'review'):
            reply = subprocess.check_output([reader, '--db', file, command, 'rent'], env={}, timeout=10)
            require(json.loads(reply)['result']['identity'] == expected, f'wrong signed reader identity: {command}')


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
        signed = subprocess.run(['codesign', '-d', '--entitlements', '-', '--xml', path],
                                check=True, capture_output=True).stdout
        require((plistlib.loads(signed) if signed else {}) == PROGRAMS[name],
                f'{name} has unexpected entitlements')
        if name != 'sigmoid-wallet':
            require(b'BEND_LIBSECP256K1' not in code, f'{name} uses secp256k1')
            imports = subprocess.run(['nm', '-u', path], check=True, capture_output=True, text=True).stdout.split()
            require(imports and not NETWORK & set(imports), f'{name} imports network functions')
    subprocess.run(['codesign', '--verify', '--deep', '--strict', app], check=True)
    check_identity(app / 'Contents/MacOS/sigmoid-view')


if __name__ == '__main__':
    inspect(Path(sys.argv[1]))
    print('Bundle contains only the desktop app, reader and public wallet')
