import base64
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from release import verify


def b64(data):
    return base64.b64encode(data).decode()


class Verification(unittest.TestCase):
    def fixture(self, root, tag, rev):
        for binary in verify.BINARIES:
            data = binary.encode()
            (root / binary).write_bytes(data)
            (root / (binary + '.json')).write_text(json.dumps(dict(binary=binary, revision=rev,
                target='linux-x86_64', sha256=sha256(data).hexdigest())))
        (root / 'capabilities.json').write_bytes(b'{}')
        statement = verify.provenance(root, tag, rev)
        (root / 'provenance.json').write_bytes(statement)
        return statement

    def test_capabilities(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tag, rev = 'v0.0.1', 'a' * 40
            self.fixture(root, tag, rev)
            verify.check_files(root, tag, rev)
            (root / 'capabilities.json').write_bytes(b'changed')
            with self.assertRaises(ValueError):
                verify.check_files(root, tag, rev)

    def test_offline(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rev = 'a' * 40
            tag = 'v0.0.1'
            statement = self.fixture(root, tag, rev)

            def run(*args):
                return subprocess.check_output(args, cwd=root, stderr=subprocess.DEVNULL)

            key = ['-newkey', 'ec', '-pkeyopt', 'ec_paramgen_curve:prime256v1', '-nodes']
            run('openssl', 'req', '-new', '-x509', *key, '-keyout', 'ca.key', '-out', 'ca.pem',
                '-subj', '/CN=Disposable CA', '-days', '1', '-addext', 'basicConstraints=critical,CA:true')
            run('cosign', 'trusted-root', 'create', '--fulcio=url=https://example.invalid,certificate-chain=ca.pem',
                '--no-default-rekor', '--no-default-ctfe', '--no-default-tsa', '--out', 'root.json')
            run('openssl', 'req', '-new', *key, '-keyout', 'leaf.key', '-out', 'csr', '-subj', '/CN=Test')
            signature = run('openssl', 'dgst', '-sha256', '-sign', 'leaf.key', 'provenance.json')

            def issue(identity):
                extensions = ['basicConstraints=critical,CA:false', 'keyUsage=critical,digitalSignature',
                              'extendedKeyUsage=codeSigning', 'subjectAltName=URI:' + identity]
                for i, value in [(1, verify.ISSUER), (2, 'workflow_dispatch'), (3, rev)]:
                    extensions.append(f'1.3.6.1.4.1.57264.1.{i}=DER:' + value.encode().hex())
                (root / 'extensions').write_text('\n'.join(extensions) + '\n')
                cert = run('openssl', 'x509', '-req', '-in', 'csr', '-CA', 'ca.pem', '-CAkey', 'ca.key',
                           '-set_serial', '1', '-days', '1', '-extfile', 'extensions', '-outform', 'DER')
                bundle = dict(mediaType='application/vnd.dev.sigstore.bundle.v0.3+json',
                              verificationMaterial=dict(certificate=dict(rawBytes=b64(cert))),
                              messageSignature=dict(messageDigest=dict(algorithm='SHA2_256',
                                  digest=b64(sha256(statement).digest())), signature=b64(signature)))
                (root / 'provenance.sigstore.json').write_text(json.dumps(bundle))

            def check(revision):
                # The disposable CA has no transparency logs. Only this fixture disables them.
                return subprocess.run([*verify.policy(root, revision), '--trusted-root', root / 'root.json',
                    '--rekor-threshold=0', '--timestamp-threshold=0', '--insecure-ignore-sct'], capture_output=True)

            issue(verify.WORKFLOW)
            valid = check(rev)
            self.assertEqual(valid.returncode, 0, valid.stderr)
            verify.check_files(root, tag, rev)
            untrusted = subprocess.run([sys.executable, verify.__file__, root, tag, rev], capture_output=True)
            self.assertNotEqual(untrusted.returncode, 0)
            (root / 'provenance.json').write_bytes(statement + b' ')
            self.assertNotEqual(check(rev).returncode, 0)
            (root / 'provenance.json').write_bytes(statement)
            self.assertNotEqual(check('b' * 40).returncode, 0)
            with self.assertRaises(ValueError):
                verify.check_files(root, 'v1.0.0', rev)
            issue(verify.WORKFLOW.replace('release.yml', 'other.yml'))
            self.assertNotEqual(check(rev).returncode, 0)
            for binary in verify.BINARIES:
                (root / binary).write_bytes(b'changed')
                with self.assertRaises(ValueError):
                    verify.check_files(root, tag, rev)
                (root / binary).write_bytes(binary.encode())
