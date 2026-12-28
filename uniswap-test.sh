#!/usr/bin/env bash
set -euo pipefail
for item in \
  'core 1.0.1 7pVk4hEm00j9tc71Y9+ssYpO6ytkeI0y7WE9P6UcmNzhxPePwyAxImuhVsTqWK9YFvzgtvzJHi64pBl4jUzKMQ==' \
  'periphery 1.4.4 S4+m+wh8HbWSO3DKk4LwUCPZJTpCugIsHrWR86m/OrUyvSqGDTXKFfc2sMuGXCZrD1ZqO3rhQsKgdWg3Hbb2Kw=='; do
  read -r package version hash <<< "$item"
  file="$1/$package.tgz"
  curl -fsSL --retry 3 "https://registry.npmjs.org/@uniswap/v3-$package/-/v3-$package-$version.tgz" -o "$file"
  test "$(openssl dgst -sha512 -binary "$file" | openssl base64 -A)" = "$hash"
  tar -xzf "$file" -C "$1" package/artifacts/contracts
done
