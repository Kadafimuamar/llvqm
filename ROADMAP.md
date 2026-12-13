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

The standard passes `cancel-x`, `cancel-cx`, and `cancel-ccx` remove identical adjacent pairs with the same ordered operands. The Lean proofs lift each involution law to circuits of arbitrary width and preserve the full circuit matrix, qubits, coefficient theory, and measurement order. [Pass proofs](LLVQM/IR/PassProofs.lean)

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

- Separately built Lean families over arbitrary Lean sorts link with type and
  width open, then use checked runtime witnesses to execute concrete instances
  with LLVM ORC. CI checks the universal composition proof, the original Nat
  regression, the independent reference, and the exact Linux x86_64 archive.
  [Release gate #11](https://github.com/llvqm/llvqm/issues/11) · [qJIT evidence](docs/QJIT.md#evidence-and-boundary)
- The CLI verifies valid `.llq` from a file or standard input. For invalid input, it reports the cause and original line number, including in files with blank lines or comments, and returns a nonzero exit status. [Current syntax processing](LLVQM/IR/Syntax.lean)
- Users can list passes and run them in the specified order. Standard error shows the IR before and after passes, per-pass timings, and the name of a failing pass. Users can pipe the `.llq` on standard output to the next command.
- Regression tests cover importing an external format, removing the intended `x` pairs, verifying the output, and exporting it. They also check that `x` gates on different qubits are preserved and that invalid inputs and unknown pass names produce diagnostics.
- Lean checks the semantic preservation proofs for all shipped standard passes. The output remains verifiable when no optimization applies.
- The benchmark circuits and run conditions are recorded so users can measure compilation time and peak memory again with the same procedure.

## Measuring performance

The first release baseline uses the Bell circuit and generated circuits with 1,024 and 4,096 gates. The measurements use fixed inputs, tool versions, environment, and repetition settings. They cover both conversion alone and conversion with verification and optimization. Python and Qiskit startup time was measured separately for QPY import. [Results and reproduction steps](docs/IR.md#optimizer-benchmark-baseline)

Track total compilation time, peak memory, output gate count, two-qubit gate count, and circuit depth. For hardware-targeted comparisons, use the same circuits, gate set, and connectivity constraints. Set numerical targets after confirming that the baseline is reproducible.

The current structural verifier prints and reparses the IR. Measure larger circuits and longer pipelines to see whether this round trip or IR construction dominates the cost, then use the results to prioritize performance work. [Current verifier](LLVQM/IR.lean)

## Large-scale circuit experiments and rewrite discovery

The Shor 21 pilot reached 6,116 gates, and greedy scheduling matched exhaustive search on all five inputs under a four-pass budget. The next program scales both the circuits and the choices available to the optimizer. It measures the benefit of discovering new rewrite rules separately from the benefit of learning when to apply them. [Complex-circuit pilot](experiments/pass-ordering-complex/README.md)

### Generate a reproducible corpus

- Import Qiskit, OpenQASM, and QIR circuits from MQT Bench and Qiskit Benchpress under explicit Apache-2.0 or MIT terms. Pin source artifacts, preserve per-input notices, and record import coverage and simulation budgets. Grow from a small import pilot to 1,000 circuits and then 10,000. Develop a one-million-gate stress subset as the importer and verifier scale. [Corpus design](corpus/README.md)
- Include clean and deliberately redundant variants of Shor 21, modular arithmetic, inverse QFT, and layered Clifford+T circuits. Generate optimization challenges with overlapping rewrites and sequences whose benefit appears several steps later. Keep clean and padded pairs together so they can measure both recovery of injected redundancy and improvements on ordinary inputs.
- Split training, development, and final evaluation by circuit family and source lineage. Keep all variants of a base circuit in the same split, deduplicate canonical LLQ, and freeze the final evaluation manifest before training or selecting rules. Record source hashes and pinned generation and import settings so each `.llq` can be reproduced.

### Generate and certify rewrite rules

- Encode local rewrite candidates in [optimization rule format v1](docs/Rules.md), with ordered operands, exact angle conditions, and explicit coefficient requirements. Use its Lean certificate interface for proofs of full-operator equality.
- Mine frequently occurring local gate windows from training circuits and enumerate alternate short sequences over the same wires. Start with windows of two to six gates on up to four wires. Group candidates by exact local semantics where supported, canonicalize wire names and side conditions, and deduplicate before sending candidates to Lean. Initial families include inverse cancellation, commutation, exact angle folding, and reversible gate simplification. Compare learned prioritization of candidate windows and replacements with bounded enumeration at the same proof budget.
- Generate Lean proof obligations for each candidate. Record the ordered operand pattern, replacement, parameter and wire conditions, and proof status. Reuse checked proof templates and a lifting theorem that embeds the local equality into arbitrary circuits. The proof must preserve the full operator including global phase, coefficient requirements, and ordered readout. The matcher must enforce every side condition used in the proof. [Standard pass guarantees](#guarantees-for-standard-passes)
- Keep candidate search and training outside the trusted compiler. Admit rules to experimental optimization only after Lean accepts the proof. Use the Mathlib-free CI job for the core checker and its use by the optimizer, and the separate Mathlib workflow for the exact semantics model and its connection to the checker. Require reproducible held-out gains within a compile-time and memory budget before promoting rules to a default pipeline. Report unique candidates, accepted proofs, and promoted rules for each family. [Core CI](.github/workflows/ci.yml) · [Semantics CI](.github/workflows/semantics.yml)

### Close the rule-discovery loop

1. Mine same-wire rotation pairs from the development corpus. Generate the v1 candidate `rz(a); rz(b) → rz(a+b)` and use the phase character's addition law as the first proof template. Compare Lean's proof outcomes with the candidate's exact angle and wire conditions before adding it to the certified catalog. [Rule proof interface](LLVQM/IR/RuleProofs.lean)
2. Match a certified rule to a contiguous window, check wire placement, exact affine conditions, and available coefficient features, then lift the local operator equality through the surrounding gates. For the initial engine, require the rewritten program to retain its coefficient assumptions and ordered readout. Record the catalog revision, rule ID, window position, bindings, and input and output LLQ hashes so the trace can be replayed.
3. Compare the same circuits and cost budget with the rule disabled and enabled. Feed proof outcomes, successful match counts, measured cost reductions, and newly exposed training windows back to the candidate queue. Keep the original instance lineage for optimized circuits. Freeze a separate final evaluation corpus before using its results. Use the existing 68-circuit pilot for development. [Import pilot](corpus/README.md#import-pilot)

The first cycle is complete when a candidate generated from imported data receives a Lean certificate, reduces the cost of a circuit, and replays to the same verified output hash. After that cycle, compare greedy and learned scheduling on a shared rule catalog and search budget.

### Run and compare optimization campaigns

- Start with 10,000 circuit, policy, and seed runs. Scale toward 100,000 runs and thousands of distinct rule candidates. Make runs sharded and resumable with a manifest that records the tool and rule-set revisions, cost function, seeds, resource limits, selected rewrites, and before and after metrics.
- Compare fixed, greedy, beam-search, and learned policies with the same rule set and search budget. Compare the existing and generated rule sets under the same policies to attribute gains. Use exhaustive search on small instances to measure the gap to an optimum. Report results by circuit family and size, including end-to-end compile time, peak memory, gate count, logical depth, and two-qubit cost after lowering to a fixed basis.
- Run whole-circuit simulation only at sizes where it is tractable. Validate large outputs through the composition of certified rewrites and structural checks. Use local simulation and fixed IBM hardware models for target-specific comparisons. Keep a small deterministic corpus and rule catalog in CI, with larger runs tracked by their campaign manifests.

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
