# Reinforcement-learning loop

Apply these instructions when running pass-ordering experiments or the
corpus-driven rule discovery loop.

## Run the loop

1. Use the toolchain in [`lean-toolchain`](lean-toolchain), the interpreter
   in [`.python-version`](.python-version), and the pinned dependencies in
   [`python/requirements.txt`](python/requirements.txt). Follow the
   [Python setup and regression commands](python/README.md).
2. Run a small seeded smoke test with a reduced `--episodes` budget
   before scaling. Use
   `python -m llvqm_rl.experiment` for the pass-ordering pilot and
   `python -m llvqm_rl.complex_experiment` for the Shor 21 and inverse QFT
   regressions. Run the loop offline. Use local simulation or a fixed IBM
   snapshot when checking a target model.
3. Feed checked `.llq` into `LLVQMClient` and `PassOrderEnv`. Draw policy
   actions from the registered Lean passes exposed by `LLVQMClient.passes`.
   Use [`corpus/run_rewrite_loop.py`](corpus/run_rewrite_loop.py) for
   mining, certified corpus rewrites, and replay.
4. Run large experiments in bounded, resumable batches. Write results to
   a run-specific path with `--output` and preserve completed results
   when retrying a batch.

## Select the next action with an LLM

1. **Export `.llq` to OpenQASM 3.0.** Run `llvqm to-qasm --binary64-qasm` on the checked
   checkpoint. Save the exact `.llq` and record any angle bindings used
   for export. For large files, scan the full OpenQASM locally and give the
   LLM summaries and relevant line excerpts. Retain adjacency across scan
   chunks and keep control and target operands in order.
2. **Select and write the next action.** Use the OpenQASM view, registered
   passes, and remaining pass budget to choose a pass or stop. In a
   one-step comparison, choose the lowest-cost improving action, or stop
   if none improves the current circuit. Record the candidate reductions
   and the source lines supporting the decision. Write the candidate
   OpenQASM to a new file, preserving declarations, operands, untouched
   angle text, and ordered measurements.
3. **Import OpenQASM 3.0 back to `.llq`.** Run
   `llvqm to-ir --from qasm --binary64-qasm` and `llvqm verify` on the written candidate.
   Independently apply the chosen action to the exact checkpoint through
   the certified optimizer. For a stop, use the checkpoint itself as the
   reference. Export and reimport this reference through the same OpenQASM
   adapter. Require the candidate reimport to match that reference
   reimport before advancing. If the check fails, retain the current
   checkpoint and report the mismatch. Use a reimport that matches the
   exact certified output as the next checkpoint. When both reimports
   agree but differ from the exact output, advance with the exact output
   and record the round-trip difference.

Use the binary64 mode for LLVQM-generated OpenQASM in this loop to recover binary64
values as exact dyadics. Carry the accepted checkpoint into the next round
and finish on stop or budget exhaustion. For each round, record the
selection, before and after metrics, and hashes of the checkpoint, input
OpenQASM, written OpenQASM, reimport, and accepted output. Use LLVQM for the
required checks. If you run an auxiliary parser, set a time limit and log
its outcome with the other validation results.

## Keep evaluation reproducible

- Group all encodings, optimized derivatives, and clean and padded variants
  of a base circuit together. Split by circuit family and source lineage,
  deduplicate canonical LLQ, and freeze the final evaluation set before
  training, mining, or tuning. Use the 68-circuit import pilot for development.
- Admit external circuits from MQT Bench and Qiskit Benchpress under
  explicit MIT or Apache-2.0 terms. Preserve source hashes, revisions, and
  license notices. Follow [the corpus admission policy](corpus/README.md).
- Compare learned and fixed-order schedules on the same inputs, certified
  actions, cost function, and pass budget. Include greedy and exhaustive
  baselines where tractable. Use gate count plus twice the two-qubit gate
  count plus logical depth by default, and record the pass penalty
  separately.
- Record the dataset and training seeds, split and input hashes, toolchain
  and rule revisions, command, and resource limits. Report before and after
  cost, selected passes, compile time, and failures by circuit family and
  size. Attribute gains from scheduling and gains from new rules with
  separate controlled comparisons.

## Gate rule admission on Lean

- Keep search and learning outside the trusted optimizer. Express candidates
  in [rule format v1](docs/Rules.md), with ordered operands, exact coefficient
  requirements, and exact angle conditions. Preserve binary64 inputs as
  exact dyadic rationals and keep π symbolic where the input supplies it.
- Require a Lean proof of full operator preservation, including global
  phase, before using a discovered rule in an experimental policy. Enforce
  every proof side condition at match time and preserve coefficient
  assumptions and ordered readout.
- Verify each rewritten `.llq` and replay the recorded rule, positions,
  and bindings to the same output hash. Use proof composition and replay
  for large circuits and simulation within the experiment budget for small
  regressions. Feed certified applications, observed cost changes, and
  newly exposed windows into the next development iteration.
