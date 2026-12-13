#!/usr/bin/env bash
set -euo pipefail

if [[ "$(uname -s)" != Linux || "$(uname -m)" != x86_64 ]]; then
    printf '%s\n' 'The v0.1.0 release archive requires a Linux x86_64 build.' >&2
    exit 1
fi
mkdir -p "$1"
output="$(cd -- "$1" && pwd)"
repo="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
version="$(awk -F '"' '$1 == "version = " { print $2 }' lakefile.toml)"
name="llvqm-v$version-linux-x86_64"
package="$work/$name"
mkdir -p "$package/bin"

lake --wfail build llvqm llvqm-qjit
install -m755 .lake/build/bin/llvqm .lake/build/bin/llvqm-qjit "$package/bin/"
bash ci/build-qjit-host.sh "$package/bin/llvqm-qir-host"
install -m644 LICENSE NOTICE docs/QJIT.md ci/install-llvm-23.sh "$package/"
llvm_config=${LLVM_CONFIG:-llvm-config-23}
printf 'llvqm=%s\ncommit=%s\nllvm=%s\nllvm_package=%s\n' \
    "$version" "$(git rev-parse HEAD)" "$("$llvm_config" --version)" \
    "$(dpkg-query -W -f='${Version}' libllvm23)" >"$package/BUILDINFO"
tar -C "$work" -czf "$output/$name.tar.gz" "$name"
(cd "$output" && sha256sum "$name.tar.gz" >"$name.tar.gz.sha256")
