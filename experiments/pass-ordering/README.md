# LLQ pass-ordering pilot

This CPU experiment learns when to apply `cancel-x`, `cancel-cx`, or
stop. The Gymnasium environment calls the Lean optimizer to check the
input and each optimized result. Both cancellation passes have proofs in
the [Lean core](../../LLVQM/IR/PassCore.lean) and the
[Mathlib matrix model](../../LLVQM/IR/PassProofs.lean).

## Reproduce the run

Build the Mathlib-free executable and install the pinned Python
dependencies using the [Python setup](../../python/README.md). Then run
from the repository root.

```sh
export PYTHONPATH="$PWD/python"
export LLVQM_CLI="$PWD/ci/.lake/build/bin/llvqm"
python -m llvqm_rl.experiment --output experiments/pass-ordering/results.json
```

The defaults use dataset seed 1729, training seeds 11, 22, and 33, and
384 episodes per seed. Each split has 12 circuits in each of four
categories. The categories favor X first, favor CX first, tie between
the two fixed orders, or favor stopping. Training and final evaluation
use disjoint patterns of X and CX runs, with matching qubit and gate
counts. Existing `.llq` examples continue to exercise the optimizer in
regression tests.

The policy uses a linear softmax with separate coefficients at each
remaining step. Its features count identical adjacent pairs and even
runs that separate matching gates. REINFORCE updates the coefficients
from the undiscounted episode reward.

Each method can apply at most two passes. Evaluation compares the learned
policy with two fixed orders and immediate stop. It also enumerates all
allowed pass lists to find the lowest final cost on each circuit. Cost is
the total gate count plus twice the two-qubit gate count plus gate depth.
Training subtracts 0.1 per pass application from the cost reduction.

[results.json](results.json) records the generator settings, circuit
hashes, dependency versions, executable checksum, learned coefficients,
and per-circuit results. Timings include policy inference and optimizer
invocations. They start after loading the checked input from the
environment. The offline CI smoke test compares two runs with identical
seeds and verifies that circuit and policy results agree across runs.

## Results on 48 held-out circuits

| Method | Mean final cost | Mean pass applications | Median time (ms) |
| --- | ---: | ---: | ---: |
| Immediate stop | 30.208 | 0 | 0.009 |
| Fixed X then CX | 6.375 | 2 | 64.097 |
| Fixed CX then X | 7.375 | 2 | 62.492 |
| Learned, seed 11 | 6.375 | 2 | 60.817 |
| Learned, seed 22 | 7.375 | 2 | 61.341 |
| Learned, seed 33 | 7.375 | 2 | 51.319 |
| Exhaustive minimum per circuit | 5.375 | | |

Each learned policy selected the same order on all 48 evaluation
circuits. Seed 11 chose X then CX. Seeds 22 and 33 chose CX then X.
The gap to the exhaustive minimum gives a reference for evaluating
future policies on these synthetic inputs.

Two full runs reproduced the generated inputs, policy weights, selected
pass lists, and cost metrics exactly. The timings are from the second run
on macOS arm64.
