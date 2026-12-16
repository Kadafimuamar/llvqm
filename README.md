# LLVQM

**[LLVQM IR](docs/IR.md)** is the core intermediate representation of LLVQM,
a low-level quantum machine in Lean 4. Its text format is `.llq`. A single
file describes a circuit, its coefficient theory and the order of its
measurement results. You can check the circuit before choosing a coefficient
ring or assigning numerical values to its angles.

```text
QIR (.ll)         ⇄ ┐
OpenQASM 3 (.qasm) ⇄ ┼─ LLVQM IR (.llq) ──→ exact matrices and readout weights
Qiskit (.qpy)     ⇄ ┘          │
                               └──→ numerical machine and simulator
```

For example, [bell.llq](examples/bell.llq) specifies the H coefficient by
two equations. Its interpretation over ℂ gives probabilities 1/2 for 00
and 11. The same IR has an interpretation over 𝔽₇ with no real probability
interpretation. Both results are [proved in Lean](LLVQM/IR/Examples/Bell.lean).

```text
llq 1
theory Bell
axiom 0 h star = h
axiom 0 2 h * h * = 1
qubit a
qubit b
gate h a
gate cx a b
measure a
measure b
```

[Automatic inference](examples/inferred.llq) supplies gate requirements
when there is no explicit theory. [Rotations](examples/rotations.llq)
uses exact expressions such as `2*theta/3` and `pi/4`.

## Build and run

The [Linux x86_64 release archive](https://github.com/llvqm/llvqm/releases)
includes the `llvqm` CLI and a qJIT example that uses system LLVM.
[Installation and qJIT examples](docs/QJIT.md#linux-x86_64-binaries)

Use Lean 4.36.0 as pinned in `lean-toolchain`. The exact semantics use
Mathlib v4.36.0. The Lean transpiler and numerical backend import only Lean's
standard library. QPY input and output also use the Qiskit Python SDK.
For a fresh checkout, fetch the precompiled Mathlib dependencies before building.

```sh
lake exe cache get Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.LinearAlgebra.Matrix.PosDef \
  Mathlib.Analysis.Complex.Trigonometric Mathlib.LinearAlgebra.UnitaryGroup \
  Mathlib.Data.Matrix.Block Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring \
  Mathlib.CategoryTheory.Limits.Preserves.Finite Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts \
  Mathlib.CategoryTheory.Limits.Types.Products Mathlib.Data.Fintype.Sigma Mathlib.Data.ZMod.Basic \
  Mathlib.RingTheory.RootsOfUnity.Complex Mathlib.RingTheory.Polynomial.Cyclotomic.Roots \
  Mathlib.Algebra.Algebra.Subalgebra.Directed Mathlib.Algebra.Star.Subalgebra \
  Mathlib.Algebra.MonoidAlgebra.Lift Mathlib.LinearAlgebra.Finsupp.LinearCombination \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum Mathlib.Tactic.LinearCombination
lake build
lake test

lake exe llvqm inspect-ir examples/bell.llq
lake exe llvqm verify examples/bell.llq
lake exe llvqm opt --passes=cancel-x --verify-each examples/bell.llq -o /tmp/optimized.llq
lake exe llvqm to-qir examples/bell.llq -o /tmp/bell.ll
lake exe llvqm to-ir /tmp/bell.ll
lake exe llvqm to-ir examples/bell.qasm -o /tmp/imported.llq
lake exe llvqm to-qasm --bind theta=pi/2 examples/rotations.llq
lake exe llvqm to-qiskit /tmp/imported.llq -o /tmp/bell.qpy
lake exe llvqm to-ir /tmp/bell.qpy
lake exe llvqm to-qasm /tmp/bell.qpy
```

Each `to-*` command reads `.llq`, `.ll`, `.qasm` or `.qpy` according to
the file extension. It imports the input into checked LLQ before emitting
the requested format. For example, `llvqm to-qir examples/bell.qasm`
performs both steps in memory. Use `to-ir` (alias `to-llq`) to save the
intermediate file.

QIR and OpenQASM 3.0 circuits with ordered measurements, reset, barriers
or single-level measurement feedback use [LLQ 3](docs/IR.md#ordered-instructions-in-llq-3).
`to-qir` and `to-qasm` accept checked LLQ 3. Static imports retain their
existing LLQ 1 and 2 output rules.

Use `-` for standard input and `-o PATH` to write a file. Select the input
format explicitly with `--from ir|qir|qasm|qiskit`. Standard input defaults
to LLQ. `inspect-ir`, `inspect-llq`, `inspect-qasm` and `inspect-qir`
report the checked IR. Failed conversions report a diagnostic on standard
error and exit nonzero.

`verify` checks an LLQ file or standard input and exits silently on success.
`opt` reads and emits checked static LLQ. Use `opt --print-passes` to list the
standard passes, and `--passes=NAME,NAME` to run them in order. See the
[optimizer options and benchmark procedure](docs/IR.md#verification-and-optimization).

Install Qiskit 2.6.3 or a later stable release in the Python environment used
for QPY. The adapter checks the installed version before loading the SDK.
The CLI uses `python3` on PATH by default. Set `LLVQM_PYTHON` to select a
different interpreter, such as the Python executable in a virtual
environment. Python runs in isolated mode and loads dependencies from the
selected interpreter's environment.

With LLVM tools on your path, the following pipeline checks an IR file,
emits QIR, passes it through LLVM bitcode and imports it back into IR.

```sh
.lake/build/bin/llvqm to-qir examples/bell.llq |
  llvm-as | llvm-dis | .lake/build/bin/llvqm to-ir --from qir -
```

### Continuous integration

The [CI workflow](.github/workflows/ci.yml) uses a separate Lake workspace
with no package dependencies. It checks semantic preservation for every
standard pass, audits the proofs for unapproved axioms, and runs the CLI tests.
Run the same Lean checks from the repository root using the pinned toolchain.

```sh
env -u LEAN_PATH -u LEAN_SRC_PATH lake -d ci --wfail test
```

CI also checks QIR, OpenQASM, and QPY conversions and runs the IBM Torino
snapshot with Qiskit Aer. The model tests run with external networking
disabled and use the CLI built by the Mathlib-free workspace.
[Local model test instructions](experiments/ibm-bell/README.md#mathlib-free-integration-tests)

The [Python pass-ordering environment](python/README.md) exposes the checked
optimizer through a versioned JSON interface and defines a seeded Gymnasium
episode. The independent [Python workflow](.github/workflows/python.yml)
checks the exact CPython version and installed package pins. It runs the
pass-ordering tests and a small certified corpus rewrite and replay offline.

The separate [Semantics workflow](.github/workflows/semantics.yml) checks
the exact gate and circuit semantics, coefficient models, ordered readout,
and Bell source certificates with Mathlib. It downloads the official Lean
4.36.0 Linux archive, verifies its SHA-256, and fetches the build artifacts
for the project's Mathlib imports and their dependencies from the official
cache. With the build dependencies above in place, run the checks locally.

```sh
lake --wfail build LLVQM.IR.Verified
lake env lean -DwarningAsError=true experiments/ibm-bell/Verify.lean
```

## LLVQM IR and the machine

[LLVQM IR](docs/IR.md) supports unitary circuits with terminal measurements.
`llq 2` records public output names and shapes separately from the physical
measurements. The CLI also reads and writes positional `llq 1` circuits.
`to-ir` on either format checks and canonicalizes the file.

OpenQASM import and export use rational radians and symbolic π by default.
Use `--binary64-qasm` for numeric tools that exchange binary64 angles. The
[machine lowering pass](LLVQM/Lowering.lean) converts closed angles to
binary64 radians for execution. Import from QIR or QPY recovers the exact
dyadic values encoded by those formats. [Adapter rules](docs/IR.md#machine-adapters)

## Lean API

`import LLVQM` exposes the IR, machine, simulator and format adapters.
`import LLVQM.IR` provides just the exact executable core. Add
`import LLVQM.IR.Verified` for the Lawvere models and proofs.

```lean
import LLVQM
open LLVQM

def bell := "llq 1\nqubit a\nqubit b\ngate h a\ngate cx a b\nmeasure a\nmeasure b"

#eval toIR <$> fromIR bell
#eval irToQIR bell
#eval irToOpenQASM bell

example (m : IR.Module) : fromIR (toIR m) = .ok m := m.parse_render

def shot (draw : Float) : Except String (List Bool) := do
  let m ← fromIR bell
  let device := StateVector.machine fun _ => draw
  return (← device.run (← m.lower)).2

#eval shot 0.25  -- .ok [true, true]
#eval shot 0.75  -- .ok [false, false]
```

| Task | Functions in `LLVQM` |
| --- | --- |
| Check and emit LLVQM IR | `fromIR`, `toIR`, `IR.Program.validate` |
| Compile a checked IR module | `IR.Module.lower`, `IR.Module.toQIR`, `IR.Module.toOpenQASM`, `Qiskit.writeIR` |
| Import into checked IR | `Program.toIR`, `QIR.readIR`, `OpenQASM.readIR`, `Qiskit.readIR` |
| Work with static and dynamic IR | `readCheckedLLQ`, `QIR.readCheckedIR`, `OpenQASM.readCheckedIR`, `IR.Dynamic.Module` |
| Translate IR text | `irToQIR`, `irToOpenQASM`, `qirToIR`, `openQASMToIR` |
| Parse and print syntax trees | `OpenQASM.parse`, `OpenQASM.Program.render`, `QIR.parse`, `QIR.Module.render` |

## Machine and correctness

[Machine.lean](LLVQM/Machine.lean) defines a `Circuit` with separate, zero-based
qubit and result addresses, an ordered instruction list, and an ordered list of
result addresses to read out. The instructions apply a gate, reset a qubit,
fence a set of wires, measure in the Z basis, or branch on a previously written
bit. A branch selects one list of operations and cannot modify result memory.

`Circuit.validate` returns a `Program` carrying a Lean proof that its checker
succeeded. It checks resource bounds, gate arities, finite angles, distinct
wire operands, and that every result read follows a write. `Machine σ`
specifies initialization, device operations, and measurement with state update.
`Machine.run` handles classical memory, sequencing, branching, and readout.

[StateVector.lean](LLVQM/StateVector.lean) implements a numerical reference
backend for small circuits. Wire 0 is the least significant basis-index bit.
Supply a function from draw number to a sample in `[0, 1)`. Independent uniform
samples give Born-rule sampling. Each measurement or reset consumes one draw.
The backend stores 2^n complex amplitudes in binary64 arithmetic. The
simulator's `run` now returns `Except String (StateVector.State × List Bool)`
and checks capacity before allocating. The default limit is 20 qubits.
Pass `StateVector.machine sample (maxQubits := 16)` to set another limit.
Increasing it by one doubles the amplitude storage. Transpilation does
not allocate a state vector.

Lean proves [`QIR.lower_encode`](LLVQM/QIR/Basic.lean) for every checked program.
[`IR.Module.lower_toQIR`](LLVQM.lean) shows that compiling LLQ through QIR
and lowering the result gives the same checked machine program as lowering
LLQ itself. These proofs concern the structured representations. [Tests.lean](Tests.lean) checks the text codecs, reverse
translation, numerical execution, and rejection of unsupported programs.

## Exact quantum semantics

`import LLVQM.Quantum` includes the transpiler and the Mathlib formalization.
`lake build` checks both. The exact semantics are noncomputable and use the
complex Hilbert space `EuclideanSpace ℂ (Fin n → Bool)` for an n-wire register.
Each basis label assigns a bit to each wire.

```lean
import LLVQM.Quantum
open LLVQM Quantum

example : probability Bell.program [false, false] = 1 / 2 :=
  Bell.program_probability false false

example : probability Bell.program [true, false] = 0 :=
  Bell.program_probability true false

example (p : Program) :
    ∑ w : Fin p.circuit.outputs.length → Bool, probability p (List.ofFn w) = 1 :=
  probability_sum p

#print axioms Bell.qir_distribution
```

- [States and channels](LLVQM/Quantum/Basic.lean) define unit vectors,
  positive semidefinite matrices, trace-one density matrices, and finite
  Kraus families satisfying ∑ᵢ Kᵢ† Kᵢ = I. The induced complex-linear map
  preserves trace. Amplification acts as the identity on an arbitrary
  finite ancilla and preserves positivity even on entangled inputs.
- [Measurement](LLVQM/Quantum/Measurement.lean) uses computational-basis
  projectors. The pure-state probability is the sum of squared amplitude
  norms over compatible labels. Conditioning requires a proof of positive
  probability. Immediate repetition returns the same outcome with certainty.
- [Gates](LLVQM/Quantum/Gates.lean) are elements of Mathlib's unitary group.
  A block-diagonal construction lifts gates to their target and controls.
  Reset measures the target, flips the one branch, and discards the outcome.
  The theorem `reset_zero` holds for every input density matrix.
- [Program semantics](LLVQM/Quantum.lean) propagate unnormalized density
  matrices and classical memory along measurement paths. Their traces are
  the path weights, so a zero-probability path requires no division. The
  readout sums weights for identical output words. Theorems show that
  probabilities lie in [0, 1] and sum to one, including after feedback.
- [The Bell calculation](LLVQM/Quantum/Bell.lean) derives the amplitudes
  of the addressed Hadamard and CNOT gates. `Bell.program_probability`
  proves the complete circuit outputs 00 and 11 with probability 1/2 each.
  `Bell.qir_distribution` transports this result through structured QIR.

For LLVQM IR, [the verified entry point](LLVQM/IR/Verified.lean) checks the
source grammar, coefficient requirements and exact semantics. Each checked
module has a unitary matrix and normalized readout weights over its own
coefficient ring. [Bell.lower](LLVQM/IR/Examples/Bell.lean) connects the
literal `.llq` example to the machine program in the probability proof.

For machine programs, `gate` accepts real angles directly and
`angle` interprets each finite binary64
parameter as its exact dyadic value. A parsed expression such as `pi/2`
has already been rounded by the frontend. The QIR and OpenQASM probability
theorems use the shared lowering semantics. They do not verify QIR or OpenQASM text parsing,
external hardware, or floating-point simulation against the mathematical model.

## Verified OpenQASM experiment

The [IBM Bell experiment](experiments/ibm-bell/README.md) checks two generated
OpenQASM files against their Lean programs, compiles them for an IBM Torino
snapshot and runs noisy simulations locally. To check just the source
certificates after `lake build`, run
`lake env lean -DwarningAsError=true experiments/ibm-bell/Verify.lean`.

## Supported language subset

### OpenQASM 3

The [reader](LLVQM/OpenQASM/Text.lean) accepts an optional
`OPENQASM 3;`, `3.0`, or `3.1` header, comments, and an optional
`include "stdgates.inc";`. The reader also recognizes standard gate names
as a convenience for headerless input. The writer emits OpenQASM 3.0.

- Scalar and fixed-size `qubit` and `bit` declarations, register broadcasts,
  and legacy `qreg` and `creg` declarations. Register and gate names use ASCII
  identifiers.
- `U`, `gphase`, and the gates from the [OpenQASM 3.0.0 reference `stdgates.inc`](https://github.com/openqasm/openqasm/blob/3.0.0/examples/stdgates.inc).
  Decimal and scientific literals denote rational radians, and `pi`, `π`,
  `tau` and `τ` retain symbolic π. Parentheses, unary signs, `+`, `-`, `*`
  and `/` are supported when the result is affine in π. Integer-only division
  uses floor division. For example, `1/2*pi` is zero and `1.0/2*pi` is π/2.
- In the exact mode, named gate definitions, `ctrl`, `negctrl`, `inv`, integer
  `pow`, and finite integer `for` ranges or sets expand into existing gates.
  Gate parameters are angles. The expander resolves them, visible compile-time
  integer constants, and indexed operands at compile time.
- Scalar and whole-register measurements by assignment, initializer
  or arrow syntax. Public output names, scalar or array types, and declaration
  and index order survive the round trip. A final copy from a local result
  into each of several public bits preserves their correlation. A measurement
  with no public result still takes place.
- Mid-circuit measurements, reset, barriers, and single-level `if` / `else`
  on one measured bit. Branch arms can contain gates, reset and barriers.
  The static expander resolves constant indices in reset and barrier operands.

[Lowering](LLVQM/OpenQASM/Basic.lean) flattens quantum registers in declaration
order. Explicit `output bit` declarations select public results. In their
absence, all declared classical bits are public. Every public bit in this
subset resolves to a measurement result. On export, LLVQM uses explicit
named outputs when the file carries their declarations. It rejects names that
are reserved in OpenQASM. If a public name also names a standard gate, the
writer emits the necessary gate definitions under fresh names in place of the
standard-library include.

The reader accounts for the global-phase conventions of OpenQASM `U` and
`stdgates.inc`'s `u2` and `u3`. The writer emits any global phase explicitly.
It writes terminating rational angles as exact decimal literals.

Both static elaboration and expansion use a 100,000-unit budget. Gate and
measurement broadcasts, generated phase instructions, and output copies
count toward the budget. LLQ import also bounds the combined number of
qubits and instructions. The writer checks the expanded form it will emit.

The round-trip contract covers the full unitary, including global phase, and
the terminal measurement operation with its public outputs. Mid-circuit
measurements, reset, feedback, runtime arithmetic, timing and calibration are
outside this subset. `--binary64-qasm` supports the flat gate syntax used by
the numerical adapters.

### Qiskit

`to-qiskit` writes a native QPY file containing one `QuantumCircuit`.
`to-ir` reads a QPY file with one circuit and bound parameters. Qiskit
classical bits are interpreted in increasing flat index order. Each must
have one terminal measurement. Qiskit count strings print the highest index
first. The adapter supports native gates corresponding to the LLQ gate
vocabulary, with closed controls. It preserves global phase, including the
phase adjustment between LLQ `u3` and Qiskit's `UGate`.
[IBM QPY documentation](https://quantum.cloud.ibm.com/docs/en/api/qiskit/qpy)

```python
from qiskit import qpy

with open("/tmp/bell.qpy", "rb") as file:
    circuit, = qpy.load(file)
```

### QIR

The [writer](LLVQM/QIR/Printer.lean) emits QIR 2.0 with one entry point,
opaque pointers, static allocation, module flags, and a labeled output array.
It selects the [Base Profile](https://github.com/qir-alliance/qir-spec/blob/main/specification/profiles/Base_Profile.md)
when the circuit fits and uses the supported subset of the
[Adaptive Profile](https://github.com/qir-alliance/qir-spec/blob/main/specification/profiles/Adaptive_Profile.md)
for circuits using reset, measurement feedback or mid-circuit measurement.

The target must provide the selected quantum instruction set. A gate maps to
`__quantum__qis__<name>__body` with doubles before pointers. The exceptions
are `cx` → `cnot__body`, `sdg` → `s__adj`, `tdg` → `t__adj`, and
`U` → `u__body`. Measurement and reset use `mz__body` and `reset__body`.
Barriers use the LLVQM convention `barrier_<width>__body`. A backend may
need additional gate decomposition or symbol mapping.

The [reader](LLVQM/QIR/Reader.lean) handles one defined function with a
numbered entry-point attribute group, static resource counts, and one
instruction or label per line. It follows unconditional branches and supports
a result read followed immediately by a conditional branch with one or two
single-block arms and a shared continuation. It accepts decimal and hex
doubles, `null` and constant `inttoptr` addresses, and some legacy typed-pointer
syntax. The `ordered` output schema uses recording order. The `llvqm`
schema reads a single group with indexed labels such as `out0` and `out1`.
For the `labeled` schema the reader supports a single group with labels
of the form `<register>_<index>`, as emitted by MQT Core. Each indexed
schema restores leaf order from the labels and checks the group size and
indices. The reader diagnoses other labeling conventions. LLQ stores the
flattened readout, and export generates fresh labels.

The default reader checks the supported static QIR 2.0 subset, including
referenced module flags, exact entry attributes, initialization in the entry
block, the four Base Profile blocks and unique non-null output labels.
It checks the declarations of called QIS functions, including calls in
both branch arms, and the declarations of called runtime functions. It
checks return and parameter types and referenced attribute groups, as well
as QIS attributes. The `mz` result pointer must be `writeonly`
and the function must be marked `"irreversible"`. The reader rejects that
marker on unitary gates, barriers and result reads. Recognized Adaptive flags
may explicitly disable backwards branching and other optional control-flow or
memory capabilities. Other module flags may use Warning (2), Append (5),
AppendUnique (6) or Max (7). The append behaviors require metadata nodes.

For the older `EntryPoint`, `requiredQubits`,
`requiredResults` spelling, opt in with `llvqm to-ir --legacy-qir INPUT.ll`
or `QIR.readIR source .legacy`. Legacy input can omit initialization, module
flags and measurement declarations and may use null labels. The default
reader never retries a failed validation in legacy mode.

Dynamic allocation, arbitrary LLVM computations, general control flow,
and binary bitcode input are unsupported. Use `llvm-dis` for bitcode and
`llvm-as` to check LLVM syntax and types independently.

## License

Copyright 2026 LLVQM Project Contributors. [Project notice](NOTICE)

LLVQM and its project-authored tools, proofs, documentation, tests, and
examples are licensed under the [Apache License 2.0](LICENSE). Third-party
corpus assets carry their own explicit Apache-2.0 or MIT designation and
upstream notices. [Corpus licensing](corpus/README.md#storage-and-licensing)
