#!/usr/bin/env bash
set -euo pipefail
mkdir -p "$RUNNER_TEMP/sigstore"
cd "$RUNNER_TEMP/sigstore"
curl -fsSL --retry 3 https://github.com/sigstore/cosign/releases/download/v3.1.7/cosign-linux-amd64 -o cosign
echo '51c91de4d1a42872db0067b48518175e8cb08f6c1d53c21bdc8cb1c552f53afe  cosign' | sha256sum -c -
chmod +x cosign
echo "$PWD" >> "$GITHUB_PATH"
