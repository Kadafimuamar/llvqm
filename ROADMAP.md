# LLVQM Roadmap

Build LLVQM into a compiler framework that takes quantum circuits from import through verification, optimization, target-specific output, and debugging. Aim for an LLVM-style workflow where developers can compose passes, reproduce results at each stage, and measure the cost of each step. [LLVM opt](https://llvm.org/docs/CommandGuide/opt.html) · [MLIR pass management](https://mlir.llvm.org/docs/PassManagement/)

## Scope

- **Features** let users combine quantum circuit verification, optimization, and target-specific lowering.
- **Developer experience** lets users reproduce transformations through the CLI and API and trace failures to their input or processing stage.
- **Performance** tracks compilation time, peak memory, and output circuit quality over time.
- Conversions among QIR, OpenQASM, and Qiskit go through verified `.llq`. [Conversion specification](docs/IR.md#machine-adapters)

## Current state

`.llq` supports 29 gates, symbolic angles, coefficient theories, and ordered terminal measurements. LLVQM provides import and export for QIR, OpenQASM, and Qiskit QPY, with exact semantics formalized in Lean. Converting circuits that use reset, mid-circuit measurement, feedback, or barriers requires extending `.llq` and its verifier. [IR specification](docs/IR.md) · [CLI and Lean API](README.md)

## First release

**Prioritize the verification and optimization CLI.** Use the current `.llq` format to verify input, run optimization passes in a specified order, verify the result, and export it to an external format.

**`verify` and `opt` accept only `.llq` input.** Use `to-ir` to import an external format, then reuse the saved `.llq` for verification and optimization. `opt` also outputs `.llq`, which you can pass to `to-qir`, `to-qasm`, or `to-qiskit`. [Current CLI](Main.lean)

### Guarantees for standard passes

**Every standard pass requires a Lean proof of semantic preservation.** For every model satisfying the input coefficient theory, the original and optimized circuits must have the same circuit matrix, including global phase, and the same weight for each ordered measurement outcome. [Exact semantics](LLVQM/IR/Backend.lean) · [Circuit and measurement semantics](LLVQM/IR/Semantics.lean)

The first standard pass, `cancel-x`, removes pairs of adjacent `x` gates on the same qubit. The Lean proof lifts `X² = I` to circuits of arbitrary width and proves that the full circuit matrix, qubits, coefficient theory, and measurement order are preserved. [Pass proofs](LLVQM/IR/PassProofs.lean)

The build checks pass proofs. The CLI checks the structure and coefficient requirements of its input and output and can verify the result after each pass. Optimization preserves symbolic angles. The existing output backends select a complex model and bind parameter values. [Structural verification](LLVQM/IR.lean) · [Lean proof checks](LLVQM/IR/Verified.lean) · [Numerical lowering](LLVQM/Lowering.lean)

### Example CLI workflow

Import an OpenQASM circuit that applies `x` twice in succession to the same qubit, remove the pair, and export the result to QIR.

```sh
llvqm to-ir input.qasm -o input.llq
llvqm verify input.llq
llvqm opt --passes=cancel-x --verify-each input.llq -o optimized.llq
llvqm to-qir optimized.llq -o output.ll
```

### First release acceptance criteria

- The CLI verifies valid `.llq` from a file or standard input. For invalid input, it reports the cause and original line number, including in files with blank lines or comments, and returns a nonzero exit status. [Current syntax processing](LLVQM/IR/Syntax.lean)
- Users can list passes and run them in the specified order. Standard error shows the IR before and after passes, per-pass timings, and the name of a failing pass. Users can pipe the `.llq` on standard output to the next command.
- Regression tests cover importing an external format, removing the intended `x` pairs, verifying the output, and exporting it. They also check that `x` gates on different qubits are preserved and that invalid inputs and unknown pass names produce diagnostics.
- Lean checks the semantic preservation proofs for all shipped standard passes. The output remains verifiable when no optimization applies.
- The benchmark circuits and run conditions are recorded so users can measure compilation time and peak memory again with the same procedure.

## Measuring performance

The first release baseline uses the Bell circuit and generated circuits with 1,024 and 4,096 gates. The measurements use fixed inputs, tool versions, environment, and repetition settings. They cover both conversion alone and conversion with verification and optimization. Python and Qiskit startup time was measured separately for QPY import. [Results and reproduction steps](docs/IR.md#optimizer-benchmark-baseline)

Track total compilation time, peak memory, output gate count, two-qubit gate count, and circuit depth. For hardware-targeted comparisons, use the same circuits, gate set, and connectivity constraints. Set numerical targets after confirming that the baseline is reproducible.

The current structural verifier prints and reparses the IR. Measure larger circuits and longer pipelines to see whether this round trip or IR construction dominates the cost, then use the results to prioritize performance work. [Current verifier](LLVQM/IR.lean)

## Proposed later milestones

| Milestone | What it enables | How to check it |
| --- | --- | --- |
| Passes and developer tools | Add more proven standard passes and make common pipelines reusable by name. Expose the same passes through the Lean API so users can reproduce failures from the saved input and pipeline. | The CLI and API agree, and the saved input and pipeline reproduce the result or diagnostic. |
| Dynamic circuits and format compatibility | Define `.llq` semantics for mid-circuit measurement, reset, feedback, and barriers. Document the IR version and the supported subset of each external format. | Import supported dynamic circuits and check measurement order and behavior after branching. Regression tests also cover loading existing `.llq` files. |
| Target-specific output | Specify a target gate set and connectivity, then apply gate decomposition, qubit placement, and routing. | The output runs on the selected target, and checks verify semantic preservation and output circuit quality. |
| Large circuits | Reduce parsing, verification, pass execution, and I/O costs in the order identified by measurements. | Time and memory improvements are reproducible under the same conditions, and tests detect regressions in semantics and circuit quality. |
| Distribution and integration | Ship a versioned CLI and API and document compatibility and upgrade steps. | Users can install the tools in a fresh environment and reproduce conversions and pass execution in CI. |

## Information needed for later decisions

- Set **performance targets** using the first release measurements and the circuit sizes users work with.
- Choose the circuits and environments that later extensions need to support, then finalize the **QIR profiles, external format versions, and hardware targets**. The first release workflow uses the formats and subsets supported by the existing adapters.
