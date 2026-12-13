#!/usr/bin/env bash
set -euo pipefail

repo="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo"
lake --wfail build +LLVQM.QJIT
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/public"
for stage in interface left right link finish consumer; do
    mkdir -p "$work/$stage/QJITExample"
done
public="$repo/.lake/build/lib/lean"
ln -s "$public/LLVQM.olean" "$work/public/"
ln -s "$public/LLVQM" "$work/public/"
# Only the public LLVQM modules and the artifacts named at each stage
# are available. In particular the consumer cannot see Lake's example build.
IFS=: read -r -a components <<< "$(lake env printenv LEAN_PATH)"
dep_path=
for component in "${components[@]}"; do
    if [[ "$component" != "$public" ]]; then dep_path="${dep_path:+$dep_path:}$component"; fi
done
build() {
    local stage=$1 module=$2
    shift 2
    local imports="$work/$stage/imports/QJITExample"
    mkdir -p "$imports"
    local previous
    for previous in "$@"; do ln -s "$work/$previous"/QJITExample/* "$imports/"; done
    LEAN_PATH="$work/$stage/imports:$work/public:$dep_path" lean --root="$repo/examples/qjit" -DwarningAsError=true \
        -o "$work/$stage/QJITExample/$module.olean" "$repo/examples/qjit/QJITExample/$module.lean"
}
build interface Interface
build left Prepare interface
build right Entangle interface
build link Linked interface left right
build finish Finish interface
build consumer Entry interface left right link finish
printf '%s\n' 'Imported the open link into a separate consumer and linked the third component.'
