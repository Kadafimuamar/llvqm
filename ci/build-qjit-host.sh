#!/usr/bin/env bash
set -euo pipefail

repo="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
llvm_config=${LLVM_CONFIG:-llvm-config-23}
version=$("$llvm_config" --version)
case "$version" in
    23.1.*) ;;
    *) printf 'Expected LLVM 23.1.x, found %s\n' "$version" >&2; exit 1 ;;
esac

read -r -a cflags <<< "$("$llvm_config" --cflags)"
link_flags=$("$llvm_config" --link-shared --ldflags --libs orcjit native irreader analysis --system-libs)
read -r -a ldflags <<< "${link_flags//$'\n'/ }"
rpath=()
if [[ "$(uname -s)" == Darwin ]]; then rpath+=("-Wl,-rpath,$("$llvm_config" --libdir)"); fi
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror "${cflags[@]}" \
    "$repo/experiments/quantum-generics/run_qir.c" "${rpath[@]}" "${ldflags[@]}" -lm -o "$1"
