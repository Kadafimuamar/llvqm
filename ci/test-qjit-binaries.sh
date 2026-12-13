#!/usr/bin/env bash
set -euo pipefail

bin=$1
evidence=$2
mkdir -p "$evidence"

"$bin/llvqm" --version
printf 'llq 1\nqubit q\ngate x q\ngate x q\nmeasure q\n' |
    "$bin/llvqm" opt --passes=cancel-x --verify-each - |
    "$bin/llvqm" verify -

run_case() {
    local type=$1 width=$2 expected=$3
    local result
    result=$("$bin/llvqm-qjit" "$type" "$width" --evidence "$evidence/$type")
    test "$result" = "$expected"
    cmp -s "$evidence/$type/instance.llq" "$evidence/$type/reference.llq"
    case "$(cat "$evidence/$type/trace.txt")" in
        *"LLVM verified, ORC compiled and invoked"*) ;;
        *) printf 'Missing native execution trace for %s\n' "$type" >&2; exit 1 ;;
    esac
}

run_case color 4 010
run_case switch 4 101
run_case composite 5 010
run_case higher 3 010
run_case erased 3 010
if cmp -s "$evidence/color/submitted.ll" "$evidence/switch/submitted.ll"; then
    printf '%s\n' 'Distinct types at width 4 submitted identical QIR.' >&2
    exit 1
fi

reject() {
    if "$@" >"$evidence/rejected.out" 2>"$evidence/rejected.err"; then
        printf '%s\n' 'Unexpectedly executed invalid input.' >&2
        exit 1
    fi
    test ! -s "$evidence/rejected.out"
    case "$(cat "$evidence/rejected.err")" in
        *"ORC compiled and invoked"*) exit 1 ;;
    esac
}
reject "$bin/llvqm-qjit" invalid-type 4
reject "$bin/llvqm-qjit" color 9
reject "$bin/llvqm-qir-host" 5 "$evidence/color/submitted.ll"
printf 'invalid qir\n' >"$evidence/invalid.ll"
reject "$bin/llvqm-qir-host" --checked 4 2 3 4598175219545276416 <"$evidence/invalid.ll"
sed 's/__quantum__qis__h__body/__quantum__qis__y__body/g' \
    "$evidence/color/submitted.ll" >"$evidence/unsupported.ll"
reject "$bin/llvqm-qir-host" --checked 4 2 3 4598175219545276416 <"$evidence/unsupported.ll"
