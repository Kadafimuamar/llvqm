# Circuit corpus design

The corpus supplies external circuits for mining local LLQ rewrites and measuring their impact at scale. Original Qiskit, OpenQASM, and QIR inputs remain traceable to a specific artifact. The optimizer and rule miner consume verified, canonical `.llq`. Each independently generated circuit instance counts once toward corpus size, even if several formats or lowering levels represent it.

## Corpus sources

The external corpus uses two sources.

| Source | Use | License evidence to capture |
| --- | --- | --- |
| MQT Bench | Start with static QAOA, Hamiltonian simulation, and random circuits. Use QPY, OpenQASM 3, and QIR Base LLVM text at the same generation and compilation settings where possible. | The 2.4.0 exporter writes an MIT notice in text exports and stores its header in QPY metadata. Pin the publisher release and verify the notice and any input-specific terms for each selected artifact. [Exporter](https://mqt.readthedocs.io/projects/bench/en/stable/_modules/mqt/bench/output.html) · [MIT license](https://github.com/munich-quantum-toolkit/bench/blob/main/LICENSE) |
| Qiskit Benchpress | Use Benchpress-authored large circuits and pinned circuit construction recipes, with different families reserved for evaluation. | The harness is Apache-2.0. Review each selected circuit and the provenance and license of each input to a recipe before admission. [Benchpress notices](https://github.com/Qiskit/benchpress/blob/main/README.md#open-source-packages) |

QASMBench is excluded throughout the corpus, including copies and derived circuits distributed by other suites such as Benchpress.

## Storage and licensing

```text
corpus/
  README.md
  sources.lock.json                 # Approved URLs, immutable revisions, terms and hashes
  licenses/<source>/<revision>/     # Applicable license, copyright and notice material
  manifests/<release>/<shard>.jsonl # Provenance, metrics and import result per input
  splits/<release>.json             # Frozen group-to-split assignments
  .cache/raw/sha256/                # Original payloads and includes, byte for byte
  .cache/llq/sha256/                # Verified canonical LLQ
```

Version the metadata, acquisition recipes, and applicable notices in Git. Fetch approved inputs into the ignored cache on demand. The original and canonical stores are content-addressed by separate SHA-256 digests. Retain all source records when deduplicating canonical LLQ so attribution survives across encodings. Public corpus bundles contain artifacts cleared for redistribution with their notices and attribution.

Project-authored corpus tools and fixtures are Apache-2.0. Admit an external asset only when its license is explicitly Apache-2.0 or MIT. Review the exact release and asset, including incorporated gate libraries, custom includes, and underlying input data used by a generator. Where upstream offers a choice of licenses, record the selected permitted license. For each admitted artifact, record `license_spdx` (`Apache-2.0` or `MIT`), the evidence URL and revision, copyright holders, and required notices. Record the applicable license and notices for each incorporated component as well. [LLVQM license](../LICENSE) · [Apache-2.0](https://spdx.org/licenses/Apache-2.0.html) · [MIT](https://spdx.org/licenses/MIT.html)

Carry the recorded license and notices through imports to `.llq`, optimized derivatives, and published bundles. Preserve a change record for converted artifacts where required. Keep the metadata alongside binary formats and canonical LLQ in the manifest so each record can be traced back to its upstream terms.

## Admission and scale

1. Verify the source checksum and load the approved input with a pinned toolchain. Use a single parameter-bound circuit per QPY file, static OpenQASM, and QIR Base LLVM text. The native OpenQASM route supports OpenQASM 3. In the pilot, archived Benchpress OpenQASM 2 sources also have a QPY derivative under Qiskit's documented `qelib1.inc` convention. Disassemble any approved QIR bitcode with a pinned `llvm-dis` and record the derived text hash. Use strict QIR import by default and record any explicit use of the legacy reader. [Qiskit OpenQASM 2 phase conventions](https://quantum.cloud.ibm.com/docs/en/api/qiskit/qasm2#openqasm-2-phase-conventions)
2. Run `llvqm to-ir --from FORMAT INPUT -o OUTPUT` and `llvqm verify OUTPUT`. Keep a structured failure for unsupported gates, control flow, reset, incompatible measurements, unsupported profiles and resource limits. Preserve the original when a supported decomposition is needed, and record the exact tool, version, options, and gate basis as a separate transformation. Retain the input's ordered readout and global phase. OpenQASM 3 uses rational and formal-π expressions by default. For QPY and QIR, compare the resulting exact rational angles against the original encoded binary64 values. Share provenance across formats and record the angle model for each artifact. [Adapter contract](../docs/IR.md#machine-adapters)
3. Begin with 60 to 100 distinct instances across the three input routes before scaling to the roadmap's 1,000- and 10,000-circuit campaigns. For the large discovery set, start with circuits of at least 1,000 gates and a connected interaction component of at least 40 qubits. Stratify by family, width, depth, and gate count. The current machine-to-LLQ importer limits the sum of declared qubits and instructions to 100,000. Stage larger inputs for the million-gate benchmark and profile the importer before increasing the limit. Keep small cross-format fixtures and Shor 21 as regressions. [Import limit](../LLVQM/Lowering.lean)

Use **over the simulation budget** as a method-specific classification. Record the largest connected component of the gate interaction graph, two-qubit depth, and non-Clifford content. A dense complex128 state for a 40-qubit component would occupy 16 TiB. For any simulation benchmark, record the method, precision, memory and wall-clock caps, and distinguish an estimated memory overrun, a measured limit, and a method that was unavailable or untested. Use Clifford and low-entanglement circuits as controls, since stabilizer or tensor-network methods may handle cases that exceed dense state-vector budgets. Run equivalence checks on small fixtures and validate giant outputs through structural verification and the composition of certified rewrites. [Aer state-vector storage](https://qiskit.github.io/qiskit-aer/stubs/qiskit_aer.StatevectorSimulator.html) · [Aer simulation methods](https://qiskit.github.io/qiskit-aer/stubs/qiskit_aer.AerSimulator.html)

## Splits and rule discovery

Each manifest row records the instance and lineage IDs, source and revision, artifact path and digest, license reference, format and profile, generation and lowering settings, importer revision and options, canonical digest, circuit metrics, import outcome, and split. Group all encodings, optimization levels, mapped copies, and derivatives of a base circuit before splitting. Group further by algorithm family and source lineage, including copies distributed by different suites. Freeze the final evaluation groups before mining or training. Report both held-out families and held-out sources where the corpus has enough independent lineages.

Mine frequent local gate windows from training groups, initially two to six gates on up to four wires. Retain the input ID and gate indices for evidence. Weight occurrences by independent circuit family so variants from one generator do not dominate the candidate ranking. Enumerate or learn to propose cheaper replacements, normalize patterns and side conditions, and check the exact local equality in Lean before use. Report proven rules per proof budget and measure rule coverage, cost changes, compilation time, and peak memory on the frozen evaluation groups. Publish general rules with their proofs and independently authored regression fixtures. Apply the recorded source terms to any distributed witness snippets. [Rewrite discovery roadmap](../ROADMAP.md#generate-and-certify-rewrite-rules)

## Import pilot

The importer records a checked dynamic LLQ 3 circuit as verified and saves
its canonical digest. The `analysis_status` value `unsupported_dynamic` marks
the lack of gate metrics and angle audit for that row. The certified rewrite
pilot draws only on static LLQ circuits.

The [source lock](sources.lock.json) selects 48 MQT Bench instances from
four families and 20 Benchpress instances from the suite's own QV, QFT,
and DTC directories. Each row in the [manifest](manifests/pilot-v1/attempts.jsonl)
records an input or a prepared derivative. The
[summary](manifests/pilot-v1/summary.json) counts original circuit instances
separately from exact LLQ encodings. This pilot assigns no training split.
The pilot counts physical terminal measurements separately from the readout
hash. The hash covers the ordered list of public wires, repeating a wire when
its result is copied and omitting private measurements.

| Route | Verified / attempted | Direct import failure |
| --- | ---: | --- |
| MQT algorithmic QPY | 0 / 48 | 36 unsupported instructions and 12 barriers |
| MQT prepared QPY | 48 / 48 | |
| MQT prepared OpenQASM 3 | 48 / 48 | |
| MQT prepared QIR Base | 48 / 48 | |
| Benchpress original OpenQASM 2 | 0 / 20 | OpenQASM version |
| Benchpress QPY derivative | 20 / 20 | |

All 68 distinct instances produced verified LLQ through the prepared routes.
They span 40 to 111 qubits and 1,057 to 68,628 gates per circuit. Each
instance has a verified version with a connected interaction component of
at least 40 qubits and at least 1,000 gates. The manifest contains 129
distinct verified LLQ encodings across all routes.

MQT inputs preserve the algorithmic QPY export. The prepared exports use
Qiskit decomposition at optimization level zero, a fixed LLQ-supported
basis, and removal of barriers for logical circuit analysis. The current
QASM exporter drops the circuit-level global phase. The pilot saves that
export and, where needed, inserts the exact dyadic phase as `gphase` in a
derived OpenQASM input. Benchpress retains the original OpenQASM 2 input
and records its Qiskit QPY derivative separately.

The OpenQASM 3 route interprets the written text in the exact affine
domain `ℚ + ℚπ`. The QPY and QIR routes audit each emitted angle against
the encoded binary64 value, including explicit global phase angles. The
manifest records both the angle domain and the required and assumed LLQ
features returned by `inspect-ir`. Alternative encodings share circuit
lineage, and each row has its own exact LLQ hash and coefficient model.
The audit checked 1,122,670 angle values from the binary encodings. In
the exact OpenQASM route, 45,682 angle fields from 24 instances contain
formal π. For example, the exact import of `p(2*pi)` retains `2*pi`, which
permits a proof that the phase gate is the identity. A binary import of
the same text contains the rational number `884279719003555/140737488355328`.
Rule proofs use the recorded symbolic and coefficient assumptions.

### Reproduce the pilot

Use Lean 4.36.0, Python 3.12 and `llvm-as`. From the repository root, run the
following commands. The partial Benchpress checkout fetches the selected
fixtures and license text.

```sh
env -u LEAN_PATH -u LEAN_SRC_PATH lake -d ci --wfail test
python3.12 -m venv /tmp/llvqm-corpus-venv
. /tmp/llvqm-corpus-venv/bin/activate
python -m pip install -r corpus/pilot-requirements.txt

benchpress=/tmp/llvqm-benchpress
revision=4c04b38a53fc231a89f1a6bc9541c1b641ed6dcf
git clone --filter=blob:none --depth 1 --no-checkout https://github.com/Qiskit/benchpress.git "$benchpress"
git -C "$benchpress" fetch --filter=blob:none --depth 1 origin "$revision"
git -C "$benchpress" checkout "$revision" -- LICENSE.txt \
  'benchpress/qasm/qv/qv_N04[0-9]_12345.qasm' 'benchpress/qasm/qv/qv_N05[0-7]_12345.qasm' \
  benchpress/qasm/qft/qft_N100.qasm benchpress/qasm/dtc/dtc_100_cx_12345.qasm
python corpus/run_pilot.py --benchpress "$benchpress" --output /tmp/llvqm-corpus-manifest
```

The local cache holds the original, prepared, and canonical payloads by
SHA-256. MQT export headers include the export date, which can change raw
hashes between runs. Compare the canonical hashes and route outcomes to
check that the import results reproduce.

## Rewrite discovery pilot

The [rewrite loop](run_rewrite_loop.py) selects one verified representation
per development instance. It uses exact OpenQASM 3 imports for MQT Bench
and the audited QPY derivatives for Benchpress. It mines adjacent rotations
on the same wire and emits a [v1 rule candidate](manifests/rewrite-v1/merge-rz.json)
when it finds RZ pairs with a supported proof template.

Lean audits the exact operator and readout proofs. The corpus runner checks
that the emitted rule is identical to the certified template, keeps the
input declarations and coefficient assumptions, and verifies the resulting
LLQ. It concatenates the exact angle terms with addition. Trace schema 2
records the first angle of each run and each subsequent angle once. A
second Lean invocation reconstructs the accumulated angle from the input and
checks the recorded positions and bindings. Replay also accepts schema 1,
which recorded the accumulated left angle at every step. Each replay must
reproduce the optimized LLQ byte for byte. The runner gives each bounded
batch of circuits its own timeout and retries unfinished jobs in smaller
batches. Lean publishes a checkpoint after each completed rewrite or replay.
Rerun the command with the same manifest and cache to resume after an
interruption. Checkpoints are keyed by the manifest, rule and implementation.
Replay also keys each result by its exact trace, and the runner still compares
rewritten and replayed bytes before publishing the report. Resumed jobs retain
their original timings.
[Rewrite runner](Rewrite.lean) · [Lean proofs](../LLVQM/IR/RuleProofs.lean)

The [results](manifests/rewrite-v1/results.json) compare each original
circuit with its rewritten version. Cost is gate count plus twice the
two-qubit gate count plus logical depth. Per-instance records include the
input, output, and trace hashes. Feedback includes remaining rotation
patterns as v1 candidates and increases in adjacent three-gate patterns.
The cache holds optimized LLQ and trace payloads. The development corpus
provides the measurements for this cycle.

The first run improved 24 of 68 circuits with 41,519 certified applications.
Total gate count went from 1,350,993 to 1,309,474, and total cost went from
1,893,046 to 1,850,672. The next candidate queue contains `merge-p` from 47
matching pairs and `merge-rx` from three.

From the repository root, run the following command after populating the
import pilot cache. Use `--manifest` and `--cache` to select a separately
reproduced import pilot and `--output` to write a separate report.
An unsplit import-pilot manifest is development input. If the manifest has
split assignments, mark every verified row and use `train`, `training`, `dev`
or `development` for rows eligible for mining. The runner rejects an instance,
family, lineage ID or canonical LLQ hash shared with a held-out row.

```sh
python3 corpus/run_rewrite_loop.py
```

### Offline Python regression

The [Python workflow](../.github/workflows/python.yml) generates small LLQ
fixtures and runs candidate generation, the Lean certificate check, and
replay. It compares rule and trace hashes, exact output including π and
symbolic angles, ordered measurements, cost, and feedback across two hash
seeds. It also checks public readout auditing and rejection of modified
bindings and unregistered rules.
The fixtures exercise these paths with the pinned CPython standard library.

From the repository root with the Mathlib build dependencies available,
run the regression locally with CPython 3.12.16.

```sh
env -u LEAN_PATH -u LEAN_SRC_PATH lake -d ci --wfail build llvqm
python3.12 -m venv --without-pip /tmp/llvqm-corpus-ci
/tmp/llvqm-corpus-ci/bin/python -I ci/check_python_environment.py
PYTHONNOUSERSITE=1 /tmp/llvqm-corpus-ci/bin/python -I corpus/tests/test_rewrite_loop.py -v
```
