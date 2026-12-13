# Pass ordering on complex circuits

This experiment tests whether a policy trained on synthetic circuits can
discover effective schedules for Shor order finding for 21 and inverse QFT.
Its action space consists of three Lean-proven cancellation passes for X,
CX, and CCX. The largest input has 17 qubits and 6,116 gates.
[Pass proofs](../../LLVQM/IR/PassProofs.lean)

## Circuits

- **Shor 21** uses base 2, nine phase qubits, a full five-qubit residue
  register, and three clean ancillas. Each controlled modular multiplier
  implements the permutation on all 21 residues and fixes the remaining
  bit patterns. The generator decomposes the permutation into controlled
  transpositions and then into X and Toffoli gates. An inverse QFT and
  ordered phase readout complete the circuit. The clean input has 5,764
  gates. [IBM Quantum order-finding construction](https://qiskit.qotlabs.org/learning/courses/fundamentals-of-quantum-algorithms/phase-estimation-and-factoring/shor-algorithm)
- **Inverse QFT** uses 12 qubits and has 84 gates in the clean input.
- **Padded inputs** insert 44 blocks of eight gates each, using four nested
  X, CX, or CCX pairs on three distinct wires. Each block is an identity
  because the three gates are involutions. The innermost pair has to
  disappear before the surrounding pairs become adjacent. The Shor variants
  use different mixtures of nesting orders. The suite also includes one
  padded inverse QFT.
- **Training inputs** contain six circuits of 432 gates. They use three
  nested pairs per identity block on a 12-qubit ring of X and Z rotations
  and nearest-neighbor CZ gates. Shor and inverse QFT appear only in
  evaluation. The two splits use different nesting patterns and seeds.

## Comparison

Each rollout gets up to four pass applications. Applying a pass earns the
reduction in `gates + 2 × two-qubit gates + logical depth` minus 0.1. A CCX
contributes one gate to this logical cost and contributes to depth. Each
policy can stop early. Policies skip passes with zero adjacent pairs, since
applying such a pass leaves the circuit unchanged.

The linear Q-learning policy sees counts of matching adjacent pairs and
counts of pairs that can be exposed by cancelling the intervening gates.
Each of three seeds trains for 512 episodes. The baselines are immediate
stop, all six fixed cyclic orders, and a greedy policy. The greedy policy
compares checked one-pass results using the full cost including depth and
the pass penalty. It stops when every candidate costs at least as much as
the current circuit. A breadth-first search computes the minimum cost reachable through
the same four-pass budget by testing distinct canonical LLQ states. Every
transition runs through the Lean CLI with per-pass verification. Training
reuses previously checked transitions to reduce process launches.

## Results

The table and archived report are from the original run. That run's greedy
baseline estimated gate-count and two-qubit reductions from adjacent pairs.

| Held-out circuit | Input gates | Learned gates | Input cost | Learned cost | Fixed X → CX → CCX | Greedy / exhaustive |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Shor 21 clean | 5,764 | 4,154 | 9,251 | 6,877 | 6,877 | 6,877 |
| Shor 21 padded A | 6,116 | 4,242 | 10,085 | 7,123 | 7,123 | 7,123 |
| Shor 21 padded B | 6,116 | 4,466–5,020 | 10,038 | 7,341–8,406 | 7,330 | 7,162 |
| Inverse QFT clean | 84 | 84 | 252 | 252 | 252 | 252 |
| Inverse QFT padded | 436 | 112–260 | 1,001 | 325–649 | 325 | 325 |

The learned columns show the range across training seeds. X → CX → CCX
was the lowest-cost single fixed order on the padded suite. Its mean cost
was 4,926, compared with 4,929.7 to 5,392.7 for the learned policies and
4,870 for greedy. Greedy matched the exhaustive result on every circuit.
On padded Shor B, the learned policies began with CCX → X → CX and
finished with CCX or X. Exhaustive search found X → CCX → X → CX at cost
7,162, visiting 23 distinct circuits.
[Raw runs and learned weights](results.json)

The original Shor inputs, learned outputs, and exhaustive outputs were
exported through the LLQ Qiskit backend and checked with local Aer state
vectors. Their phase probabilities agreed with the analytic order-six
distribution, and continued fractions on the phase peaks recovered order
6 and factors 3 and 7. The check uses local simulation throughout.
[Phase validation](validation.json)

## Reproduce

From the repository root, use Lean 4.36.0 and Python 3.12.

```sh
env -u LEAN_PATH -u LEAN_SRC_PATH lake -d ci --wfail test
python3.12 -m venv /tmp/llvqm-complex
. /tmp/llvqm-complex/bin/activate
python -m pip install -r python/requirements.txt
export PYTHONPATH="$PWD/python"
export LLVQM_CLI="$PWD/ci/.lake/build/bin/llvqm"
python -m llvqm_rl.complex_experiment --output /tmp/llvqm-complex-results.json
python -m unittest discover -s python/tests -v
```

The report contains input hashes, the optimizer binary hash, schedules,
logical metrics, and elapsed times. Elapsed times cover each evaluated
rollout and vary by machine and load. A second run with the same seeds
reproduced the learned weights, schedules, costs, and exhaustive results.
The modular multiplier regression tests every input basis state with both
values of its control, including restoration of the three scratch qubits.

For the independent phase-distribution check, install the pinned local
simulation environment into the same virtual environment.

```sh
python -m pip install -r experiments/ibm-bell/requirements.txt
python experiments/pass-ordering-complex/verify_shor.py /tmp/llvqm-complex-results.json
```
