"""Verify a downloaded release without contacting GitHub or Sigstore."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

REPO = 'paymog/sigmoid-wallet'
WORKFLOW = f'https://github.com/{REPO}/.github/workflows/release.yml@refs/heads/main'
ISSUER = 'https://token.actions.githubusercontent.com'
ROOT = Path(__file__).with_name('trusted_root.json')
BINARIES = ('sigmoid', 'sigmoid-wallet', 'sigmoid-view', 'sigmoid-mcp', 'sigmoid-connect')


def provenance(directory, tag, revision):
    if not re.fullmatch(r'v[0-9]+\.[0-9]+\.[0-9]+', tag) or not re.fullmatch('[a-f0-9]{40}', revision):
        raise ValueError('Expected vMAJOR.MINOR.PATCH and the full commit SHA')
    checksums = {'capabilities.json': sha256((directory / 'capabilities.json').read_bytes()).hexdigest()}
    for binary in BINARIES:
        manifest = binary + '.json'
        for name in (binary, manifest):
            checksums[name] = sha256((directory / name).read_bytes()).hexdigest()
        data = json.loads((directory / manifest).read_bytes())
        if (data['binary'], data['revision'], data['target'], data['sha256']) != (
                binary, revision, 'linux-x86_64', checksums[binary]):
            raise ValueError('Unexpected build manifest: ' + manifest)
    return (json.dumps(dict(source='https://github.com/' + REPO, tag=tag, revision=revision,
                            builder=WORKFLOW, sha256=checksums), indent=2, sort_keys=True) + '\n').encode()


def policy(directory, revision):
    return ['cosign', 'verify-blob', '--bundle', directory / 'provenance.sigstore.json',
            '--certificate-identity', WORKFLOW, '--certificate-oidc-issuer', ISSUER,
            '--certificate-github-workflow-sha', revision, '--certificate-github-workflow-trigger', 'workflow_dispatch',
            directory / 'provenance.json']


def check_files(directory, tag, revision):
    if (directory / 'provenance.json').read_bytes() != provenance(directory, tag, revision):
        raise ValueError('Release provenance or checksums do not match')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('tag')
    parser.add_argument('revision')
    args = parser.parse_args()
    if sha256(ROOT.read_bytes()).hexdigest() != '6494e21ea73fa7ee769f85f57d5a3e6a08725eae1e38c755fc3517c9e6bc0b66':
        raise ValueError('Untrusted Sigstore root')
    subprocess.run([*policy(args.directory, args.revision), '--trusted-root', ROOT], check=True)
    check_files(args.directory, args.tag, args.revision)
    print('Verified all Linux x86-64 binaries, build manifests and capabilities.json')
