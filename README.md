# llvqm

LLVQM is a low-level abstraction of a gate-based quantum machine in Lean 4.
It is also the common representation for a bidirectional transpiler between
a circuit subset of OpenQASM 3 and static QIR in LLVM assembly.

```text
OpenQASM 3  ⇄  OpenQASM.Program  ⇄  LLVQM.Program  ⇄  QIR.Module  ⇄  LLVM .ll
```

## Build and run

Use Lean 4.36.0 as pinned in `lean-toolchain`. The exact semantics use
Mathlib v4.36.0. The transpiler and numerical backend import only Lean's
standard library. For a fresh checkout, fetch the precompiled Mathlib
dependencies before building.

```sh
lake exe cache get Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.LinearAlgebra.Matrix.PosDef \
  Mathlib.Analysis.Complex.Trigonometric Mathlib.LinearAlgebra.UnitaryGroup \
  Mathlib.Data.Matrix.Block Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build
lake test

lake exe llvqm to-qir examples/bell.qasm -o /tmp/bell.ll
lake exe llvqm to-qasm /tmp/bell.ll
lake exe llvqm to-qiskit /tmp/bell.ll -o /tmp/bell.json
lake exe llvqm inspect-qasm examples/feedback.qasm
lake exe llvqm inspect-qir examples/bell.ll
```

Use `-` for standard input. Without `-o`, the tool writes to standard output.
Failed conversions report a diagnostic on standard error and exit nonzero.
The `inspect` commands print Lean's debug representation of the circuit.

With LLVM tools on your path, you can also pass a program through LLVM bitcode.

```sh
.lake/build/bin/llvqm to-qir examples/feedback.qasm |
  llvm-as | llvm-dis | .lake/build/bin/llvqm to-qasm -
```

## Lean API

```lean
import LLVQM
open LLVQM

def bell : String := "OPENQASM 3.0;
include \"stdgates.inc\";
qubit[2] q;
h q[0];
cx q[0], q[1];
bit[2] c = measure q;"

#eval openQASMToQIR bell
#eval openQASMToQIR bell >>= qirToOpenQASM

def shot (draw : Float) : Except String (List Bool) := do
  let p ← fromOpenQASM bell
  let device := StateVector.machine fun _ => draw
  return (← device.run p).2

#eval shot 0.25  -- .ok [true, true]
#eval shot 0.75  -- .ok [false, false]
```

| Task | Functions in `LLVQM` |
| --- | --- |
| Parse and print syntax trees | `OpenQASM.parse`, `OpenQASM.Program.render`, `QIR.parse`, `QIR.Module.render` |
| Translate syntax trees | `OpenQASM.Program.toQIR`, `QIR.Module.toOpenQASM` |
| Lower text to a checked machine program | `fromOpenQASM`, `fromQIR` |
| Emit text from a checked machine program | `toOpenQASM`, `toQIR` |
| Emit an OpenQASM tree and separate readout indices | `OpenQASM.encodeWithReadout` |
| Translate text directly | `openQASMToQIR`, `qirToOpenQASM` |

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
It also proves [`OpenQASM.Program.lower_toQIR`](LLVQM.lean), which states that
compiling an OpenQASM syntax tree through QIR and lowering directly give
the same machine program or error. These proofs concern the structured
representations. [Tests.lean](Tests.lean) checks the text codecs, reverse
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

The proof boundary starts at the LLVQM circuit. `gate` accepts real angles
directly. For a translated program, `angle` interprets each finite binary64
parameter as its exact dyadic value. A parsed expression such as `pi/2`
has already been rounded by the frontend. The QIR and OpenQASM probability
theorems use the shared lowering semantics. They do not verify text parsing,
external hardware, or floating-point simulation against the mathematical model.

## Verified OpenQASM experiment

The [IBM Bell experiment](experiments/ibm-bell/README.md) checks two generated
OpenQASM files against their Lean programs, compiles them for an IBM Torino
snapshot and runs noisy simulations locally. To check just the source
certificates after `lake build`, run
`lake env lean -DwarningAsError=true experiments/ibm-bell/Verify.lean`.

## Supported language subset

### OpenQASM 3

The [reader and writer](LLVQM/OpenQASM/Text.lean) accept an optional
`OPENQASM 3;`, `3.0`, or `3.1` header, comments, and an optional
`include "stdgates.inc";`. Standard gate names are always available.
The writer emits OpenQASM 3.0.

- Scalar and fixed-size `qubit` and `bit` declarations, decimal indices,
  register broadcasts, and legacy `qreg` and `creg` declarations.
- `U`, `gphase`, and the [standard gates](https://openqasm.com/versions/3.1/language/standard_library.html)
  including controlled gates, adjoints, swaps, and legacy aliases. Angles
  support decimal and scientific notation, `pi`, `π`, `tau`, `τ`, parentheses,
  unary signs, and `+`, `-`, `*`, `/`. Integer subexpressions use exact
  integers, with floor division as in the pinned Qiskit importer. Thus
  `1/2*pi` is zero and `1.0/2*pi` is π/2. Mixed arithmetic and the final
  conversion to radians use binary64.
- Register or scalar measurement by assignment, bit declaration initializer,
  arrow syntax, or discarded result. Reset and barrier are supported.
- A single-bit `if` with optional `else`, negation, and comparisons with
  0, 1, false, or true. Each arm may contain gates, resets, and barriers.
  See [feedback.qasm](examples/feedback.qasm).

[Lowering](LLVQM/OpenQASM/Basic.lean) flattens registers in declaration order.
Explicit `output bit` declarations select results. In their absence, the
default is the last value written to each named measurement slot in address
order. Discarded measurements use scratch slots. With implicit readout,
the writer packs written slots in address order and updates all branch
references. Unused slot numbers and spare capacity can change during this
round trip. The writer uses terminal
copies into an output register for reordered, repeated, or selected outputs.
It uses the LLVQM-specific `pragma llvqm no_outputs` when measurements exist
but none are returned. Other tools may ignore that pragma. The directive
occupies one line. Additional text in its payload is rejected.

Lowering has a cumulative budget of 100,000 expansion units. Gates,
measurements, resets and branches each cost one unit per expanded instruction.
Both arms count. A barrier costs one plus its wire count. Each declared
output bit and each copied output bit costs one unit. Sparse references to
large registers remain possible. Use `ast.lowerWithLimit budget` to set the
limit explicitly after `OpenQASM.parse`.

User-defined gates, gate modifiers, runtime arithmetic, loops, nested
conditions, general assignments, timing, and calibration are outside this
subset. Names, comments, and symbolic angle expressions are not preserved.

#### Reading projected results with Qiskit

The pinned Qiskit importer cannot load explicit output copies or the custom
pragma. For such circuits, use `llvqm to-qiskit INPUT.ll`. Its JSON contains
the QASM with compact classical memory and the zero-based indices of the
public bits in QIR recording order. This preserves omitted, repeated and
reordered results. A Qiskit counts key starts with the highest index.

```python
import json
from pathlib import Path
from qiskit import qasm3

bundle = json.loads(Path("/tmp/bell.json").read_text())
circuit = qasm3.loads(bundle["qasm"])

def public_bits(key):
    return "".join(key[-1 - i] for i in bundle["outputs"])
```

Sum counts of keys with the same public bits. The mapping only handles
classical result layout. The backend must support the gates and control flow.

### QIR

The [writer](LLVQM/QIR/Printer.lean) emits QIR 2.0 with one entry point,
opaque pointers, static allocation, module flags, and a labeled output array.
It selects the [Base Profile](https://github.com/qir-alliance/qir-spec/blob/main/specification/profiles/Base_Profile.md)
for circuits with terminal, non-repeated qubit measurements and no reset or
feedback. Otherwise it uses the [Adaptive Profile](https://github.com/qir-alliance/qir-spec/blob/main/specification/profiles/Adaptive_Profile.md).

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
syntax. It retains output leaves in recording order and flattens tuple and
array grouping. Labels are regenerated.

The default reader checks the supported static QIR 2.0 subset, including
referenced module flags, exact entry attributes, initialization in the entry
block, the four Base Profile blocks, the `mz` declaration and unique
non-null output labels. For the older `EntryPoint`, `requiredQubits`,
`requiredResults` spelling, opt in with `llvqm to-qasm --legacy-qir INPUT.ll`
or `fromQIR source .legacy`. Legacy input can omit initialization, module
flags and measurement declarations and may use null labels. The default
reader never retries a failed validation in legacy mode.

Dynamic allocation, arbitrary LLVM computations, general control flow,
and binary bitcode input are unsupported. Use `llvm-dis` for bitcode and
`llvm-as` to check LLVM syntax and types independently.
