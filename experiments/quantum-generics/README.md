# Nat-indexed LLVQM IR

`Family := (N : Nat) → Fragment N` uses the existing `LLVQM.IR.Program`.
Each `Fragment N` carries a Lean proof that it uses the shared ordered
`N`-wire interface and the implicit coefficient theory, with readout still
open. The first Lean module links the preparation and entangling families.
The entry module imports that linked family and links the final X gate while
`N` remains open. The final readout accepts `List (Fin N)`.
[IR family](QuantumGenerics/WidthIR.lean) · [First link](QuantumGenerics/Linked.lean) · [Entry](QuantumGenerics/Entry.lean)

Lean checks that the exact operator of a link is `U_right * U_left` for every
`N`. The proof uses matrix equality, so it includes global phase. Lean also
checks associativity and rejects a link between `Fragment N` and
`Fragment (N + 1)`. At instantiation, the ordinary LLQ checker attaches a
certificate to the exact selected program with its readout.
[Proofs](QuantumGenerics/Proof.lean) · [Instantiation](QuantumGenerics/WidthIR.lean)

The compiled host takes `N` on the command line. It compares its selected
program to a separately constructed concrete LLQ circuit, checks that its
rendered QIR parses back to the same QIR and machine circuit, and runs the
LLVQM state-vector reference. ORC compiles the QIR generated for each request.
The host verifies LLVM IR, the entry signature and the static resource
counts, then invokes the compiled entry twice with different fixed samples.
A minimal QIS runtime applies the gates to a local state vector and returns
bits in QIR output order.
[Host instantiator](QuantumGenerics/Demo.lean) · [ORC harness](run_qir.c)

## Reproduce

Use the repository Lean toolchain, a C compiler and LLVM 23.1.x with its native
target and shared library. Set `LLVM_CONFIG` if `llvm-config` is outside `PATH`.

```sh
LLVM_CONFIG=/path/to/llvm-config bash experiments/quantum-generics/run.sh
```

The script builds the family and host once, then checks all seven supported
widths from 2 through 8. For `N=3`, the two samples produce `100` and `011`.
For `N=5`, they produce `10000` and `01111`. It also checks that out-of-range
requests emit zero bytes and that QIR generated for `N=3` is rejected before
execution at `N=5`. The experiment was run with Lean 4.36.0 and LLVM 23.1.7
on arm64 macOS.

The experiment covers ordered composition on a common register, `Nat`-indexed
specialization, and host ORC execution against a simulator. The Lean proof
covers exact LLVQM circuit semantics. QIR text correspondence and native
execution are checked by the runner and rely on the LLVQM adapter, LLVM and
the test runtime. The separate concerns of a general linker, arbitrary type
descriptors and a persistent JIT cache remain open.
[Vastitas linking](https://github.com/MGYamada/Vastitas/issues/1055) · [Instantiation](https://github.com/MGYamada/Vastitas/issues/1056) · [Generics](https://github.com/MGYamada/Vastitas/issues/1057) · [ORC JIT](https://github.com/MGYamada/Vastitas/issues/1058)
