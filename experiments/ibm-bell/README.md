# Verified Bell measurements on an IBM Torino snapshot

This local experiment starts with two generated OpenQASM 3 files. Both
prepare the Bell state (|00⟩ + |11⟩)/√2. [zz.qasm](zz.qasm) measures both
wires directly. [xx.qasm](xx.qasm) applies a Hadamard to each wire before
measurement. The second setting tests coherence that a Z-only check misses.

## What Lean checks

[Verify.lean](Verify.lean) embeds the two files with `include_str`. For each,
Lean checks that the file equals the OpenQASM output of the LLQ backend,
that lowering the LLQ module recovers the same validated program,
and that the two-bit ideal output is 00 or 11 with probability 1/2 each.
The X-basis proof also shows equality of the full density matrices before
and after the basis change. Both certificates use only `propext`,
`Classical.choice` and `Quot.sound`. Lean checks the transitive axiom
dependencies of both certificates and rejects any outside this list.
The runner also treats warnings as errors.

This is a per-file guarantee. A change to the canonical text, even a change
in formatting, requires rechecking. Text parsing, Qiskit compilation, and
physical noise are outside the proof. [run.py](run.py) checks the text round
trip through LLQ and QIR. It constructs the Qiskit circuits through LLQ and
QPY and uses Qiskit's OpenQASM importer for the reference operator. It checks
support for each physical instruction and wire,
the measurement map, and the ideal output probabilities of the compiled
two-wire circuit to absolute tolerance 10⁻¹² before sampling. It also checks
each entry of the two-qubit operator, including the global phase recorded
by the transpiler, against the corresponding imported circuit with absolute
tolerance 10⁻¹². This detects a missing pair of Hadamards even though the
ideal Bell probabilities agree in both bases.

## Reproduce locally

Run from the repository root. The source certificates need only the Lean
project and its pinned dependencies.

```sh
lake build
lake env lean -DwarningAsError=true experiments/ibm-bell/Verify.lean
```

The full run uses Python 3.12 in an isolated environment. It rechecks the
certificates before simulation and prints JSON to standard output.

```sh
python3.12 -m venv /tmp/llvqm-bell
/tmp/llvqm-bell/bin/python -m pip install -r experiments/ibm-bell/requirements.txt
/tmp/llvqm-bell/bin/python experiments/ibm-bell/test_integration.py -v
/tmp/llvqm-bell/bin/python experiments/ibm-bell/run.py > /tmp/llvqm-bell/run.json
```

The integration tests compare every QIR, OpenQASM and QPY conversion through
[LLVQM IR](../../docs/IR.md) and check the two possible Bell results in the
local simulator. They also check
parameter binding in [rotations.llq](../../examples/rotations.llq).
The tests compare full matrices for large symbolic angles and `u3` and check
readout order in QPY. The OpenQASM round trip also checks phase-sensitive static
expansion and parses the emitted typed outputs and measurement copies with the
reference parser. The literal Bell certificates use the binary64 adapter.
The tests reject feedback at the LLQ boundary. Other negative
controls include a missing basis change, an added global phase and an incomplete
proof in a temporary copy. With both `llvm-as` and `llvm-dis` on PATH, the
conversion tests also pass through bitcode.

### Mathlib-free integration tests

With the Python environment above and LLVM's `llvm-as` and `llvm-dis` on
`PATH`, run the CI checks from the repository root.

```sh
env -u LEAN_PATH -u LEAN_SRC_PATH lake -d ci --wfail test
LLVQM_CLI="$PWD/ci/.lake/build/bin/llvqm" \
  /tmp/llvqm-bell/bin/python experiments/ibm-bell/test_integration.py -v Integration
```

This suite exercises both Bell basis circuits with the Mathlib-free CLI
and compares the compiled operator, measurement mapping, and ideal
probabilities. It also checks that seeded Aer runs with the bundled
Torino noise model produce correlated outcomes in both bases. GitHub
Actions runs the suite in an isolated network namespace. The full suite
also rechecks the Mathlib Bell certificates.

### Snapshot and layouts

No IBM account, token or remote job is used. The [IBM fake backend](https://quantum.cloud.ibm.com/docs/en/guides/local-testing-mode)
is `FakeTorino` with a snapshot dated 2025-02-26. Qiskit Aer simulates the
compiled instructions using the snapshot noise model and the density-matrix
method. The two layouts use the same logical circuits. The baseline is
(0, 1). The second pair minimizes the sum of the two readout error estimates
and the CZ error over the snapshot's CZ edges. That sum ranks pairs and
is not a modeled failure probability.

## Recorded run

The recorded X-basis circuit used a barrier before the basis change. Its
source hash in [results.json](results.json) refers to that earlier revision.

Each row contains 4,096 shots. Agreement means the fraction of shots with
equal bits, (N₀₀ + N₁₁) / 4096. Strings use Qiskit's c[1]c[0] order.

| Physical wires | Basis | 00 | 01 | 10 | 11 | Agreement |
|---|---|---:|---:|---:|---:|---:|
| 0, 1 | ZZ | 1652 | 360 | 369 | 1715 | 82.20% |
| 0, 1 | XX | 1684 | 355 | 411 | 1646 | 81.30% |
| 92, 99 | ZZ | 2022 | 35 | 43 | 1996 | 98.10% |
| 92, 99 | XX | 1971 | 45 | 44 | 2036 | 97.83% |

Both compiled circuits use one CZ. The readout error estimate for wire 0
is 16.67%, compared with less than 1% on each of wires 92 and 99. These
are snapshot simulation results. Agreement is not state fidelity, and
current QPU performance cannot be inferred from these samples. See
[results.json](results.json) for source hashes, versions, seeds, circuit
depths, gate counts, and error estimates.
