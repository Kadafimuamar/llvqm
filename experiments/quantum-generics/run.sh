#!/usr/bin/env bash
set -euo pipefail

experiment=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
cd -- "$experiment/../.."

llvm_config=${LLVM_CONFIG:-llvm-config}
work=$(mktemp -d "${TMPDIR:-/tmp}/llvqm-quantum-generics.XXXXXX")
trap 'rm -rf -- "$work"' EXIT

lake build quantum-generics +QuantumGenerics.Proof
emit=.lake/build/bin/quantum-generics

LLVM_CONFIG="$llvm_config" bash ci/build-qjit-host.sh "$work/run-qir"

for n in 2 3 4 5 6 7 8; do
    "$emit" "$n" > "$work/$n.ll"
    zeros=$(printf '%0*d' "$((n - 1))" 0)
    ones=${zeros//0/1}
    expected=$(printf '1%s\n0%s' "$zeros" "$ones")
    actual=$("$work/run-qir" "$n" "$work/$n.ll")
    if [[ "$actual" != "$expected" ]]; then
        printf 'N=%d produced unexpected outcomes\n%s\n' "$n" "$actual" >&2
        exit 1
    fi
    printf 'N=%d: %s, %s\n' "$n" "${actual%$'\n'*}" "${actual#*$'\n'}"
done

if cmp -s "$work/3.ll" "$work/5.ll"; then
    printf 'Different widths emitted identical QIR\n' >&2
    exit 1
fi

for invalid in 0 1 9 bogus; do
    if "$emit" "$invalid" > "$work/rejected.ll" 2> "$work/error"; then
        printf 'Unexpectedly accepted N=%s\n' "$invalid" >&2
        exit 1
    fi
    test ! -s "$work/rejected.ll"
done

if "$work/run-qir" 5 "$work/3.ll" > "$work/rejected.out" 2> "$work/error"; then
    printf 'Unexpectedly executed QIR at the wrong width\n' >&2
    exit 1
fi
test ! -s "$work/rejected.out"
[[ $(< "$work/error") == 'QIR resource counts disagree with the requested width' ]]
printf 'Rejected invalid widths and a cross-width QIR request\n'
