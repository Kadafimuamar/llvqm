#!/usr/bin/env bash
set -euo pipefail

. /etc/os-release
if [[ "$ID" != ubuntu || "$VERSION_ID" != 24.04 || "$(uname -m)" != x86_64 ]]; then
    printf '%s\n' 'Expected Ubuntu 24.04 x86_64 for the LLVM 23 system packages.' >&2
    exit 1
fi
key="$(mktemp)"
trap 'rm -f "$key"' EXIT
curl --fail --silent --show-error --location --retry 3 \
    https://apt.llvm.org/llvm-snapshot.gpg.key --output "$key"
fingerprint="$(gpg --batch --show-keys --with-colons "$key" | awk -F: '$1 == "fpr" && !seen++ { print $10 }')"
test "$fingerprint" = 6084F3CF814B57C1CF12EFD515CF4D18AF4F7421
install -Dm644 "$key" /etc/apt/keyrings/llvqm-llvm.asc
printf '%s\n' 'deb [signed-by=/etc/apt/keyrings/llvqm-llvm.asc] https://apt.llvm.org/noble/ llvm-toolchain-noble-23 main' \
    > /etc/apt/sources.list.d/llvqm-llvm.list
apt-get update
apt-get install -y --no-install-recommends "$@"
