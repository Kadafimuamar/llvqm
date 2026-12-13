# LLVQM IR

LLVQM IR is the core intermediate representation of LLVQM. Its `.llq`
encoding describes an exact circuit and the algebra needed to interpret
its coefficients. It can leave the coefficient ring open. For example,
[bell.llq](../examples/bell.llq) has a complex model and a model over the
field with seven elements. The same file gives different kinds of measurement
results in those two models.

## Try it

After [setting up Lean and Mathlib](../README.md#build-and-run), run the
following from the repository root.

```sh
lake build
lake test
lake exe llvqm inspect-ir examples/bell.llq
lake exe llvqm inspect-ir examples/inferred.llq
lake exe llvqm inspect-ir examples/coefficients.llq
lake exe llvqm inspect-ir examples/rotations.llq
lake exe llvqm to-ir examples/rotations.llq
lake exe llvqm to-qasm --bind theta=pi/2 examples/rotations.llq
lake exe llvqm to-qir examples/bell.llq
lake env lean -DwarningAsError=true LLVQM/IR/Examples/Bell.lean
lake env lean -DwarningAsError=true LLVQM/IR/Examples/Rotations.lean
```

The [Lake configuration](../lakefile.toml) lists `bell.llq` and
`rotations.llq` as inputs to the proofs that embed them with `include_str`.
Editing either file alone triggers a recheck on `lake build` or `lake test`.
For example, swapping the arguments of CX gives a legal gate with a different
control. The proof identifying the Bell program then fails. The last two
commands above let you run each proof directly with warnings as errors.

The CLI accepts `-` for standard input and `-o PATH` for output. Its report
uses zero-based wire addresses. A successful report says which assumptions
suffice for the gates. The report also indicates when the built-in complex
model is available. Other theories require a separate existence proof.
An unmet requirement gives a nonzero exit and identifies the one-based gate
position, gate name and missing feature.

## File format

Use one statement per line. Whitespace separates fields. A `#` starts a
comment through the end of its line. Blank lines and comments may occur
anywhere. The static forms start with `llq 1` or `llq 2`. The following grammar
uses brackets for optional fields, braces for repetition and quoted literals
for exact spellings.

```text
file        = "llq" "1" body | "llq" "2" body [readout]
body        = [theory] {declaration} {gate} {measurement}
theory      = "theory" name
declaration = "use" feature
            | "op" name nat
            | "axiom" nat term "=" term
            | "bind" "h" term
            | "angle" name
            | "qubit" name
feature     = "hadamard" | "phase" | "cyclotomic" | "half"
gate        = "gate" gateName {angleExpr} {wireName}
measurement = "measure" wireName
readout     = "readout" {"output" name shape {slot}}
shape       = "bit" | "bit[" positiveNat "]"
slot        = nat
angleExpr   = piece {"+" piece}
piece       = (integer | ["-"] generator | integer "*" generator) ["/" positiveNat]
generator   = "pi" | "π" | parameterName
```

Names are case-sensitive. They start with an ASCII letter, underscore or
non-ASCII character. Subsequent characters can also be ASCII digits. The
operation, angle and wire declarations share a namespace. The names `h`,
`star`, `neg`, `pi` and `π` are reserved. Declare user-defined operations
before using them. All declarations precede all gates and measurements.

Qubits are allocated in declaration order and initialized to zero.
Gate operands start with the required angles and end with distinct wire
names, controls first. Each terminal measurement appends one internal slot.
Slots are numbered from zero. Each wire appears at most once in this list.
With positional `llq 1` readout, all slots are public in measurement order.
LLVQM emits `llq 2` when a `readout` section specifies the public results.
Each `output` declares a unique name, a scalar or array shape, and one slot
per bit in index order. A slot can appear in several outputs or be private.
`readout` without any `output` lines declares zero public results. The
physical measurements still contribute to the final quantum state.

```text
llq 2
qubit a
qubit b
gate h a
gate h b
measure a
measure b
readout
output answer bit 0
output copy bit[1] 0
```

`answer` and `copy[0]` receive the same measurement value from `a`. The
measurement of `b` is private. See [machine adapters](#machine-adapters)
for the supported external conversions.

### Ordered instructions in LLQ 3

Dynamic imports use `llq 3`. It uses the same declarations, gate syntax and
angle expressions as the static forms. After the declarations, gates,
measurements, resets, barriers and branches execute in source order. A gate's
operands and coefficient requirements are checked in both arms of every branch.

```text
llq   = "llq" "3" [theory] {declaration} {instruction} readout
instruction = action | "measure" wireName slot | branch
action = gate | "reset" wireName | "barrier" {wireName}
branch = "if" slot {action} ["else" {action}] "end"
```

Each `measure` writes a fresh result slot, starting at zero. A branch reads an
earlier slot once and takes its first arm for 1 or its `else` arm for 0. A
missing `else` is empty. Multiple branches may execute in sequence. The
terminal `readout` section names public bits and may refer to any measurement
slot, including the same slot more than once. A `readout` with no output
declarations exposes no classical bits. Adapters resolve writes to a reused
classical destination to the appropriate slot at each read.

```text
llq 3
qubit control
qubit data
gate h control
measure control 0
if 0
gate x data
end
reset control
measure control 1
measure data 2
readout
output answer bit[2] 2 1
```

Use `llvqm to-ir examples/feedback.qasm -o feedback.llq` or
`llvqm to-ir examples/feedback.ll -o feedback.llq`, then
`llvqm verify feedback.llq`. Both `to-qasm` and `to-qir` write this form.
The dynamic scope covers single-level feedback on one measured bit.
Nested branches, branch-local measurement and runtime loops are outside it.
The Lean functions `IR.Dynamic.execute` and `IR.Dynamic.observe` take a proof
that the module's coefficient presentation admits the standard complex model.
`opt` and `to-qiskit` diagnose `llq 3` inputs.

## Coefficients and obligations

The ambient structure is a commutative ring with involution. A declaration
`op f k` adds an operation of arity `k`. Arity zero introduces a constant.
In `axiom n left = right`, both terms are in postfix notation and the
variables range from `?0` through `?(n−1)`, written as concrete indices.
Each side must consume its operands and leave exactly one term.

| Term tokens | Meaning |
| --- | --- |
| `0`, `1`, `2`, `h` | Ring constants, with `2` expanded to `1 + 1`, and the default H coefficient |
| `x neg`, `x star` | Additive inverse and involution |
| `x y +`, `x y *` | Addition and multiplication |
| `x y f` for `op f 2` | Apply the declared binary operation in source order |

For example, `op root 0`, `op f 1` and `axiom 1 ?0 f f = ?0`
declare a constant and an involutive unary operation. A single
`bind h root f` selects the closed term `f(root)` for the H coefficient.
The binding selects a term for gate construction. It does not rewrite
occurrences of the symbol `h` in equations. Write equations about the
selected term, as in [coefficients.llq](../examples/coefficients.llq).

With no `theory` line, the reader assumes the requirements inferred from
the gates. An explicit `theory Name` instead uses the listed `use`
features and checked equations. The name labels this local presentation.
Imports are available only in an explicit theory.

| Feature | Obligation |
| --- | --- |
| `hadamard` | The selected coefficient satisfies h⁎ = h and 2h² = 1 |
| `phase` | A coherent half-angle character on the rational vector space of angles |
| `cyclotomic` | The character satisfies Φₙ(u(4π/n)) = 0 for every positive n |
| `half` | A self-adjoint coefficient b with 2b = 1 |

The executable checker also recognizes two finite proofs of the H
requirement. For a selected postfix term `t`, supply
`axiom 0 t star = t` and `axiom 0 2 t * t * = 1`, substituting the actual
tokens for every `t`. Alternatively declare `op s 0` with the three equations
`s star = s`, `s s * = 2` and `s t * = 1`, each prefixed by `axiom 0`.
[The Bell example](../examples/bell.llq) uses the first form. It requires
no roots of unity. File equations are data. They introduce no global Lean
axioms.

## Gates and angles

The gate spellings, wire counts and parameter counts follow
[LLVQM.Gate](../LLVQM/IR/Gate.lean). Every nonempty angle list requires
`phase`. Any occurrence of `pi` or `π` in that list also requires
`cyclotomic`. The table gives the **additional** requirements.

| Gates | Angles | Wires | Additional requirements |
| --- | ---: | ---: | --- |
| `id x z` | 0 | 1 | none |
| `y s sdg t tdg` | 0 | 1 | cyclotomic |
| `h` | 0 | 1 | hadamard |
| `sx` | 0 | 1 | hadamard, cyclotomic |
| `rx` | 1 | 1 | hadamard |
| `ry` | 1 | 1 | half, cyclotomic |
| `rz p` | 1 | 1 | none |
| `U u3` | 3 | 1 | half, cyclotomic |
| `gphase` | 1 | 0 | none |
| `cx cz swap` | 0 | 2 | none |
| `cy` | 0 | 2 | cyclotomic |
| `ch` | 0 | 2 | hadamard |
| `crx` | 1 | 2 | hadamard |
| `cry` | 1 | 2 | half, cyclotomic |
| `crz cp` | 1 | 2 | none |
| `cu` | 4 | 2 | half, cyclotomic |
| `ccx cswap` | 0 | 3 | none |

An angle is a single field, such as `theta/3+pi/4`, `2*theta/3`,
`theta+-phi` or `-3/2`. A constant denotes radians. A denominator must
be a positive integer. There is no decimal or floating-point syntax,
parameter multiplication or function application. Normalization collects
rational coefficients without reducing the angle modulo 2π.

## Checked modules

[LLVQM.IR](../LLVQM/IR.lean) is the executable core. `IR.Program` contains
the presentation, calls and output indices. `IR.Module` additionally carries
a proof that reading the emitted text recovers exactly that program. Use
`fromIR` to read a file or `IR.Program.validate` to check a generated program.
The printer groups declarations, removes comments, reduces fractions and
spells π as `pi`. It preserves the coefficient theory, the ordering of angle
terms, the wire numbering and the readout order.

```lean
import LLVQM.IR
open LLVQM

def pair : IR.Program where
  qubits := ["a", "b"]
  code := [⟨.h, [], [0]⟩, ⟨.cx, [], [0, 1]⟩]
  outputs := [0, 1]

#eval toIR <$> pair.validate
example (m : IR.Module) : fromIR (toIR m) = .ok m := m.parse_render
```

Files with positional output still use `llq 1`. The old command `inspect-llq` and entry points
`LLVQM.LLQ` and `LLVQM.LLQ.Checker` remain available for compatibility.
They re-export the legacy declarations, including qualified names such as
`LLVQM.LLQ.Call.gate`, `LLVQM.LLQ.Term.var` and `LLVQM.LLQ.readTerm_sound`.
For imports of individual implementation files, change the module prefix
from `LLVQM.LLQ.` to `LLVQM.IR.`.
Use the `LLVQM.IR` namespace for new Lean code and
`LLVQM.IR.Verified` for the mathematical library.

## Machine adapters

Import `LLVQM` for the [machine lowering](../LLVQM/Lowering.lean) and
[external adapters](../LLVQM.lean). The CLI recognizes LLQ (`.llq`),
QIR (`.ll`), OpenQASM (`.qasm`) and Qiskit QPY (`.qpy`).
Use `--from ir|qir|qasm|qiskit` to select a format explicitly. Every
external input goes through checked LLQ before an external backend runs.

* `to-ir` on IR checks and prints its canonical form. It works even when
  no complex realization is known. Use this path to keep a symbolic circuit.
* `to-qir`, `to-qasm` and `to-qiskit` compile IR with the standard complex
  model. The built-in proof covers the default H binding and presentations
  with no equations or only the two H equations in [bell.llq](../examples/bell.llq).
  Other equations and custom H bindings are rejected by this backend.
  They remain available for interpretation with a Lean `Assignment`.
* Repeat `--bind NAME=ANGLE` for each parameter used in the circuit.
  Each value must be a closed IR expression, for example `-pi/3+1/2`.
  Missing, duplicate and undeclared bindings are errors. The compiler
  collects rational radians and π coefficients separately. OpenQASM export
  writes exact expressions by default. For numerical adapters, lowering
  reduces symbolic π by the gate's phase-sensitive period and evaluates the
  resulting angle in binary64. Non-finite results fail machine validation.
* Static OpenQASM import preserves typed public outputs and the terminal
  measurement projection in `llq 2`. QIR's ordered schema validates
  container types and flattens results in recording order. A one-to-one QIR
  readout imports as positional `llq 1`. QIR readout with copied or private
  results imports as `llq 2`, with a generated `out` register for any
  recorded results. QPY export requires a one-to-one public readout.
* Dynamic OpenQASM 3.0 and the supported QIR 2.0 Adaptive subset import into
  `llq 3`. Exact OpenQASM preserves symbolic angles in both branch arms and
  the public output names and shapes. The QIR round trip preserves the
  binary64 circuit and ordered flat public bits. OpenQASM's expansion limits
  count both branch arms on import and export. See the supported
  [QIS and QIR output schemas](../README.md#qir).
* The QPY adapter requires Qiskit 2.6.3 or a later stable release. It checks
  the installed version before importing Qiskit and runs the selected Python
  interpreter in isolated mode. QPY import shares one physical Z measurement
  for repeated terminal measurements of the same wire into distinct destinations.
  Public references follow Qiskit's flat classical-bit order.
* Imported angles are the exact dyadic rationals of the front end's stored
  values. For example, an already evaluated `pi/2` becomes
  `884279719003555/562949953421312` radians. Signed zeros both become zero.
  Imported programs infer their coefficient requirements and use generated
  wire names. Keep the original IR to preserve symbolic π and user equations.
* The default OpenQASM interpretation reads decimals and scientific notation as rational
  radians, keeps `pi` and `tau` as formal multiples of π, and preserves the
  phase factors introduced by OpenQASM gate conventions. Addition,
  subtraction, and scaling by rational constants preserve the affine form.
  Untyped integer-only angle arithmetic uses floor division. Static integer
  expressions retain declared widths. Unsigned operations wrap modulo
  2ⁿ at each operation for `uint[n]`, and fixed-width signed operations
  diagnose overflow and truncate division toward zero. Same-signedness
  fixed-width operands use the wider width. Unsupported integer promotions
  produce a diagnostic.
  Expressions outside this affine fragment are rejected. Formal π introduces
  the LLQ cyclotomic requirement. The existing `--exact-qasm` flag selects
  the same mode. Use `--binary64-qasm` in both directions when exchanging
  evaluated binary64 values with numerical tools. Gate expressions use the
  same binary64 arithmetic inside statically elaborated gate definitions and
  branches as in flat input. Non-finite values produce a diagnostic.
  QIR and QPY values retain their encoded dyadics.

### Periods and global phase

LLQ `U` uses the matrix convention of Qiskit's `UGate`. The built-in
OpenQASM `U(θ, φ, λ)` multiplies that matrix by exp(iθ/2).
In OpenQASM's reference `stdgates.inc`, `u3` multiplies the LLQ `U` matrix
by exp(−i(φ+λ)/2), and `u2` uses the same convention with θ = π/2.
OpenQASM import makes these phases explicit. When writing OpenQASM, LLQ
`U` is emitted as `p(λ)`, `ry(θ)`, then `p(φ)`, with the additional
global phase for LLQ `u3` emitted as `gphase`.
Uppercase `CX` uses the reference controlled `U(π, 0, π)`, including its
relative phase on the control. Lowercase `cx` is the controlled Pauli X.
[OpenQASM built-in gates](https://openqasm.com/versions/3.0/language/gates.html#built-in-gates) ·
[OpenQASM 3.0.0 reference standard gates](https://github.com/openqasm/openqasm/blob/3.0.0/examples/stdgates.inc)

Only numerical lowering reduces the symbolic π term. The IR printer and
formal semantics keep the original angle. The periods below preserve all
matrix entries, including the sign of a controlled rotation.
[The proof of `gate_reducePi`](../LLVQM/IR/Period.lean) applies to every
gate and arbitrary real radian offsets before rounding.

An exactly representable radian angle keeps its binary64 value. For large
angles with symbolic π contributions or inexact radian values, the
backend first reduces each argument by its gate-specific period. The
precision of π grows with the angle magnitude, and lowering checks the
error bound before accepting the rounded remainder.

| Gate | Argument periods in source order |
| --- | --- |
| `rx ry rz crx cry crz` | 4π |
| `p cp gphase` | 2π |
| `U` | 4π, 2π, 2π |
| `cu` | 4π, 2π, 2π, 2π |
| `u3` | 2π, 4π, 4π |

For example, `rx 18014398509481985*pi` reduces to a rotation by π.
A shift of 2π in the first argument of `u3` changes the signs of both
its U matrix and its global phase, so the signs cancel. The Qiskit
QPY backend emits native global phase gates and `UGate` for this gate.

## Verification and optimization

`llvqm verify INPUT` checks LLQ and exits with status 0 on success.
Source diagnostics report the file or stream, the physical line number,
and the reason. Symbolic angles and coefficient theories can be checked
before an output backend chooses a model or binds an angle.

`llvqm opt INPUT [-o OUTPUT]` reads and writes static LLQ. Use `-` for standard
input. Without `--passes`, it checks and prints canonical LLQ. Use
`--passes=NAME,NAME` to run the named passes from left to right.
`cancel-x` removes pairs of adjacent X gates on the same wire.
`cancel-cx` removes pairs of adjacent CX gates with the same ordered
control and target. `cancel-ccx` removes pairs of adjacent Toffoli gates
with the same ordered controls and target. Each pass also removes matching
pairs exposed during its run. Convert external input to LLQ with `to-ir`,
then pass the output of `opt` to a format backend.

```sh
llvqm opt --print-passes
llvqm to-ir input.qasm -o input.llq
llvqm opt --passes=cancel-x --verify-each --time-passes input.llq -o optimized.llq
llvqm verify optimized.llq
llvqm to-qir optimized.llq -o output.ll
```

`--verify-each` checks the result of every pass. `--print-ir-before-all` and
`--print-ir-after-all` show each pass's input and output on standard error.
`--time-passes` reports nanoseconds for reading, parsing and checking,
canonical validation, each pass, additional verification, and output.
Standard output carries the final LLQ when `-o` is omitted.

`--json` emits the checked final LLQ and its structured circuit data in
the [optimizer JSON schema](../python/README.md#optimizer-interface).

[Optimization rule format v1](Rules.md) describes local rewrite candidates,
their exact angle conditions, and the Lean certificate interface.

Import `LLVQM.IR.Passes` to access `IR.Pass.run`. The Mathlib-free Lean proof
covers every standard pass. It proves the involution laws for X, CX, and
CCX acting on basis amplitudes. It also checks that the passes preserve
readout order and coefficient assumptions.
CI audits these theorems for transitive axiom dependencies. The full
verified library instantiates the core proof with the Mathlib matrix model
and derives preservation of the full circuit operator and ordered readout
weights.
[Core proofs](../LLVQM/IR/PassCore.lean) · [Axiom audit](../ci/ProofAudit.lean) ·
[Matrix proofs](../LLVQM/IR/PassProofs.lean)

### Optimizer benchmark baseline

Build the CLI with `lake build llvqm`. Use `examples/bell.llq` and the two
generated inputs below. For each input, run the three commands once to
warm up and then five times in order. Use a monotonic wall clock around
each process and record its peak resident memory. The optimized workflow
combines the elapsed times of the second and third commands and takes
the larger of their two memory peaks.

```sh
work=$(mktemp -d)
cli=.lake/build/bin/llvqm
for groups in 256 1024; do
  awk -v n="$groups" 'BEGIN {
    print "llq 1\nqubit q"
    for (i = 0; i < n; i++) print "gate x q\ngate x q\ngate h q\ngate z q"
    print "measure q"
  }' > "$work/gates-$((groups * 4)).llq"
done
input="$work/gates-4096.llq"
"$cli" to-qir "$input" -o "$work/output.ll"
"$cli" opt --passes=cancel-x --verify-each --time-passes "$input" -o "$work/optimized.llq"
"$cli" to-qir "$work/optimized.llq" -o "$work/output.ll"
```

The original baseline used Lean 4.36.0 on macOS 27.2.1 arm64. Wall times are
medians, and RSS values are the highest per-process peaks reported by
`wait4` across the five samples.

| Input | Gates before → after | Convert (ms / MiB) | Optimize and convert (ms / MiB) |
| --- | ---: | ---: | ---: |
| Bell | 2 → 2 | 42.30 / 37.50 | 83.64 / 37.45 |
| Generated | 1,024 → 512 | 49.02 / 38.34 | 95.73 / 38.06 |
| Generated | 4,096 → 2,048 | 109.20 / 39.91 | 182.34 / 39.25 |

On the 4,096-gate input, the median times were 34.239 ms for parsing and
checking, 32.330 ms for canonical input validation, 0.076 ms for
`cancel-x`, and 10.274 ms for post-pass verification. QPY import of Bell
with Qiskit 2.6.3 took 481.40 ms. Starting the selected Python interpreter
and running `from qiskit import qpy` took 473.04 ms when measured separately.

After the checker began buffering consecutive gates, a separate run on the
same platform measured `opt --passes=cancel-x --time-passes -` with one qubit
and repeated `gate x q` lines. The table shows the median of five samples
after one warm-up. Both columns are CLI stage timings.

| Gate count | Parse and check (ms) | Canonical input validation (ms) |
| ---: | ---: | ---: |
| 4,096 | 3.41 | 4.12 |
| 32,768 | 25.47 | 32.88 |
| 98,304 | 64.21 | 83.41 |

## Meaning and verification in Lean

```lean
import LLVQM.IR.Verified

open LLVQM.IR
#check LLVQM.IR.Module.parse_sound
#check LLVQM.IR.Module.unitary
#check LLVQM.IR.Module.evaluate_matrix
#check LLVQM.IR.Module.readout_sum
#check LLVQM.IR.Module.evaluate_readout
#check LLVQM.IR.Module.realizable_of_lower
#check LLVQM.IR.Module.lower_toQIR
#check LLVQM.IR.Pass.preservesCircuit
#check LLVQM.IR.Pass.preservesReadout
#check Call.ofMachine_matrix
#check gate_reducePi
#check Bell.lower
#check frontend_sound
#check angle_eval_sound
#check address_sound
#check readTerm_sound
#check Assignment.coefficient_preserves
#check Closed.gate_entry
#check Closed.circuit_eq_of_functor_eq
#check Closed.read_unitary
#check Conjugation.differentFunctors
#check Exact.gate_eval_symbolic
#check Bell.bell_checked
#check Bell.agrees
#check Bell.no_probability
#check Examples.reversed_certified
```

* [Backend](../LLVQM/IR/Backend.lean) gives each checked module a unitary
  matrix and normalized readout weights over its own closed-term ring.
  Both evaluate in any assignment. Importing a machine gate preserves
  its full complex matrix. Successful numerical lowering implies existence
  of a nontrivial model. The QIR round trip preserves the lowered machine
  program. The proofs do not bound the error of binary64 simulation.
* [Syntax](../LLVQM/IR/Syntax.lean) and [Checker](../LLVQM/IR/Checker.lean)
  are executable with Lean's standard library. For every successful
  `read s = .ok p`, `frontend_sound` gives a derivation consuming the
  source and checking the declarations, operands, output order and
  coefficient requirements. The angle grammar specifies signs, rational
  multiples and sums. `angle_eval_sound` relates the parsed angle to its
  real value under any substitution. `address_sound` identifies the name
  at the resolved index in the declaration list. The [postfix rules](../LLVQM/IR/Postfix.lean)
  specify stack effects and argument order independently of the reader.
  Inference need not find minimal assumptions or prove arbitrary equations.
* [Certification](../LLVQM/IR/Certification.lean) exposes `pending` for
  clients with their own proofs. Combine its result with a proof of
  `Discharged p` via `certify`. [Presentations](../LLVQM/IR/Examples/Presentations.lean)
  uses symmetry to certify reversed equations. It also exhibits a checked
  theory containing 0 = 1 and proves it has no nontrivial model.
* [Theory](../LLVQM/IR/Theory.lean) and [Category](../LLVQM/IR/Category.lean)
  quotient terms by equational derivability. A map from n to m consists
  of m terms in n variables. Substitution gives composition. Evaluation in
  a model preserves finite products. The terminal context has size zero,
  and a binary product has size n + m. [Algebra](../LLVQM/IR/Algebra.lean)
  proves that composing the H arrow with itself gives the identity.
* [Closed](../LLVQM/IR/Closed.lean) constructs the ring of closed terms
  `Closed p`. Each term gives an arrow 0 → 1. The coefficient theory includes
  the equations valid in every assignment for the program. Its internal
  signature includes `Term.half` and `Term.spin a` for the half-angle phase
  at each rational affine angle. These are internal symbols, with no extra
  postfix tokens in LLVQM IR 1. [Lawvere](../LLVQM/IR/Lawvere.lean) proves the
  required identities in this ring, including all cyclotomic identities
  when provided. Evaluating the arrow for any gate entry gives the
  corresponding matrix entry in the chosen model. Equal evaluation functors
  therefore give equal gate and circuit matrices. [Conjugation](../LLVQM/IR/Examples/Conjugation.lean)
  shows that the standard and conjugate phases on ℂ give different S gates
  and different evaluation functors.
* [Coefficients](../LLVQM/IR/Coefficients.lean) constructs the directed
  union A = colimₙ ℤ[1/2, ζₙ] inside ℂ, with complex conjugation and
  transition maps for divisibility. It proves the universal property for
  compatible ℤ-algebra maps. The positive H coefficient comes from stage 8.
* [Phase](../LLVQM/IR/Phase.lean) and [Symbolic](../LLVQM/IR/Symbolic.lean)
  use the group ring over A on finitely supported rational exponents.
  The coefficient records the π contribution. Other exponents represent
  the unit radian and named parameters. Specialization sends u(α) to
  exp(iα/2), commutes with involution and preserves circuit matrices and
  readout weights. [Rotations](../LLVQM/IR/Examples/Rotations.lean)
  checks the actual example, composes the two fractional rotations and
  identifies the half-angle phase of π/4 with ζ₁₆.
* [Gates](../LLVQM/IR/Gates.lean) proves conditional unitarity.
  [Agreement](../LLVQM/IR/Agreement.lean) proves full matrix equality
  with `Quantum.gate` for all 29 gates and arbitrary real substitutions,
  including global phases. In particular Rz(2π) = −I and Rz(4π) = I.
* [Semantics](../LLVQM/IR/Semantics.lean) separates `Assignment`,
  `Program.Realizable` and `Probability`. Weights are sums of hermitian
  squares. A probability interpretation preserves addition and sends
  one to one in the nonnegative reals. Multiplicativity is a separate
  `Independent` hypothesis for products. [Bell](../LLVQM/IR/Examples/Bell.lean)
  proves equal weights at 00 and 11 and zero elsewhere. Each nonzero
  outcome has probability 1/2 whenever an interpretation exists.
  Over 𝔽₇ with h = 2 the two weights are 4 and 4, totaling 1 modulo 7.
  Additivity and normalization preclude a real probability interpretation there.

The [entry module](../LLVQM/IR/Verified.lean) checks the transitive axioms of
the main results during the build. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed.
