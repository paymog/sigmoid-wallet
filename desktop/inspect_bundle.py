"""Check the programs and permissions in Sigmoid.app."""
import hashlib
import json
from pathlib import Path
import plistlib
import sqlite3
import subprocess
import sys
import tempfile

PROGRAMS = ('sigmoid-desktop', 'sigmoid-view', 'sigmoid-wallet')
LICENSES = {
    'OpenSSL.txt': '7d5450cb2d142651b8afa315b5f238efc805dad827d91ba367d8516bc9d49e7a',
    'libsodium.txt': '508a76d186356c0dd807a670ef510964f8724557024796a2c426c6c0e19ab683',
    'secp256k1.txt': 'a735999c7e5649df6fcda6fb06ab97435851c392b1b93494ae8725f37441632f',
}
FILES = {'Contents/Info.plist', 'Contents/_CodeSignature/CodeResources',
         *(f'Contents/Resources/{name}' for name in LICENSES),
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


def check_crypto(programs):
    # Public vectors from test_eth.py and test_spl.py, without their Python dependencies.
    address = '0x9858effd232b4033e47d90003d41ec34ecaeda94'
    body = '83aa36a78084773594008506fc23ac0082520894' + '12' * 20 + '880de0b6b3a764000080c0'
    raw = '0x02f3' + body
    signed = ('0x02f876' + body + '01a01861212f199e66d97a6e0831422f2dabe17d08a20aeaafdf375b23f8323d4e53'
              'a024c475d87a7aaddee2ecd174230d1f75b56fc19afe2394fd6f7b4ff87e9d863d\n')
    payer = 'HAgk14JpMQLgt6rVgv7cBQFJWFto5Dqxi472uT3DKpqk'
    block = '1thX6LZfHDZZKUs92febYZhYRcXddmzfzF2NvTkPNE'
    message = ('spl:AQADBvA2J2JGp1ud4zSe1CsV4jL2UY/CD1/NTx1k6B+b0lj3L7tT+9lCrxUgKz+UmmTh8YYMXstBZebFTXpVgj36'
               'uzWE/eZBHuqhd6RrMS0Gr9Q+PscolvbgxzEZzaSIX1ggQF1dXV1dXV1dXV1dXV1dXV1dXV1dXV1dXV1dXV1dXV1d'
               'AQIDBAUGBwgJCgsMDQ4PEBESExQVFhcYGRobHB0eHyAG3fbh12Whk9nL4UbO63msHLSF7V9bN5E6jPWFfv8AqQAB'
               'AgMEBQYHCAkKCwwNDg8QERITFBUWFxgZGhscHR4fAQUEAQMCAAoMEQAAAAAAAAAJ')
    fields = ('eth', 'sepolia', address, 'rent')
    frame = 'sigmoid:1:' + ''.join(''.join('+' + c for c in s) + ';' for s in fields)
    expected = hashlib.sha256((frame + raw).encode()).hexdigest()
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / 'public.db'
        with sqlite3.connect(file) as db:
            db.executescript('''PRAGMA user_version=1;
                CREATE TABLE profiles(name,chain,network,address,path);
                CREATE TABLE evm_plans(id,name,sender,raw,state);
                CREATE TABLE sol_plans(id,name,network,payer,hash,message);''')
            db.execute("INSERT INTO profiles VALUES('alice','eth','sepolia',?,?)", (address, "m/44'/60'/0'/0/0"))
            db.execute("INSERT INTO evm_plans VALUES('rent','alice',?,?,'prepared')", (address, raw))
            db.execute("INSERT INTO profiles VALUES('bob','sol','devnet',?,?)", (payer, "m/44'/501'/0'/0'"))
            db.execute("INSERT INTO sol_plans VALUES('token','bob','devnet',?,?,?)", (payer, block, message))

        overrides = {key: '/usr/lib/libsqlite3.dylib' for key in ('BEND_LIBCRYPTO', 'BEND_LIBSODIUM', 'BEND_LIBSECP256K1')}

        def run(name, *args, data='', env=overrides):
            profile = ('(version 1)(allow default)(deny network*)'
                       '(deny file-read* (subpath "/opt/homebrew") (subpath "/usr/local"))')
            reply = subprocess.check_output(['/usr/bin/sandbox-exec', '-p', profile, programs / name,
                                             '--db', file, *args], input=data.encode(), env=env, timeout=10)
            return json.loads(reply)['result']

        for command in ('plan', 'review'):
            require(run('sigmoid-view', command, 'rent', env={})['identity'] == expected,
                    f'wrong signed reader identity: {command}')
        review = run('sigmoid-view', 'review', 'token')
        require(review['outputs'][0]['to'] == '4wBqpZM9xaSheZzJSMawUKKwhdpChKbZ5eu5ky4Vigw'
                and all(c['result'] != 'fail' for c in review['checks']), 'wrong SPL review')
        result = run('sigmoid-wallet', 'validate-return', '1', 'rent', expected, 'alice', 'sepolia', data=signed)
        require(result['signed'] and result['txid'] == '0x30d1c5b53b63d93be858209d4a82040aacfa058a9349d62605db645639781636',
                'wrong EVM signature recovery or transaction hash')


def inspect(app):
    found = {str(p.relative_to(app)) for p in app.rglob('*') if not p.is_dir() or p.is_symlink()}
    require(found == FILES, f'unexpected or missing files: {sorted(found ^ FILES)}')
    info = plistlib.loads((app / 'Contents/Info.plist').read_bytes())
    require(not set(HOOKS) & info.keys(), 'the app registers an external entry point')
    require(info['LSMinimumSystemVersion'] == '15.0', 'wrong minimum macOS version')
    for name, digest in LICENSES.items():
        path = app / 'Contents/Resources' / name
        require(not path.is_symlink() and hashlib.sha256(path.read_bytes()).hexdigest() == digest,
                f'wrong license: {name}')
    for name in PROGRAMS:
        path = app / 'Contents/MacOS' / name
        require(not path.is_symlink(), f'{name} is a link')
        libraries = subprocess.run(['otool', '-L', path], check=True, capture_output=True, text=True).stdout
        require(not any(f'/{f}.framework' in libraries for f in FRAMEWORKS), f'{name} links a browser engine')
        for line in libraries.splitlines()[1:]:
            library = line.strip().split(' (compatibility version')[0]
            require(library.startswith(('/usr/lib/', '/System/')) and '..' not in Path(library).parts,
                    f'{name} links {library}')
        build = subprocess.check_output(['vtool', '-show-build', path], text=True)
        require([line.split()[1] for line in build.splitlines() if line.strip().startswith('minos ')] == ['15.0'],
                f'{name} requires the wrong macOS version')
        code = path.read_bytes()
        for word in SIGNER + DEBUG:
            require(word not in code, f'{name} contains {word.decode()}')
        signed = subprocess.run(['codesign', '-dv', '--entitlements', '-', '--xml', path],
                                check=True, capture_output=True)
        require(not signed.stdout, f'{name} has unexpected entitlements')
        require(b'runtime)' in signed.stderr, f'{name} lacks the hardened runtime')
        if name != 'sigmoid-desktop':
            require(b'OpenSSL 3.6.5 ' in code and b'1.0.22\0' in code, f'{name} lacks pinned OpenSSL or libsodium')
        if name == 'sigmoid-wallet':
            require(b'libsecp256k1 0.8.0\0' in code, 'wallet lacks pinned secp256k1')
        if name != 'sigmoid-wallet':
            require(b'BEND_LIBSECP256K1' not in code and b'secp256k1_context_create' not in code,
                    f'{name} uses secp256k1')
            imports = subprocess.run(['nm', '-u', path], check=True, capture_output=True, text=True).stdout.split()
            require(imports and not NETWORK & set(imports), f'{name} imports network functions')
    subprocess.run(['codesign', '--verify', '--deep', '--strict', app], check=True)
    check_crypto(app / 'Contents/MacOS')


if __name__ == '__main__':
    inspect(Path(sys.argv[1]))
    print('Bundle contains only the desktop app, reader and public wallet')
