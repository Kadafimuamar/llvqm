# Python pass-ordering environment

Use CPython 3.12.16 as pinned in [`.python-version`](../.python-version) and
the packages pinned in [requirements.txt](requirements.txt).
The environment uses the same Lean optimizer built by the Mathlib-free CI.
Run these commands from the repository root.

```sh
env -u LEAN_PATH -u LEAN_SRC_PATH lake -d ci --wfail test
python3.12 -m venv /tmp/llvqm-rl
/tmp/llvqm-rl/bin/python -I -m pip install --no-deps --only-binary=:all: -r python/requirements.txt
/tmp/llvqm-rl/bin/python -I -m pip check
/tmp/llvqm-rl/bin/python -I ci/check_python_environment.py python/requirements.txt
export PYTHONPATH="$PWD/python"
export LLVQM_CLI="$PWD/ci/.lake/build/bin/llvqm"
/tmp/llvqm-rl/bin/python -s -m unittest discover -s python/tests -v
```

## Optimizer interface

`LLVQMClient` uses the executable passed to its constructor, then
`LLVQM_CLI`, then `llvqm` on `PATH`. Its `passes` property lists registered
passes. `optimize(source, passes=())` accepts LLQ text and returns an immutable
circuit with canonical LLQ, gates, ordered outputs, and structural metrics.
It verifies the input and each pass result through the Lean CLI. A fixed
pass sequence can serve as a baseline.

```python
from pathlib import Path

from llvqm_rl import LLVQMClient, PassOrderEnv

source = Path("examples/bell.llq").read_text(encoding="utf-8")
client = LLVQMClient()
baseline = client.optimize(source, ("cancel-x",))
print(baseline.metrics)

env = PassOrderEnv([source], client=client)
observation, info = env.reset(seed=42)
observation, reward, terminated, truncated, info = env.step(1)
observation, reward, terminated, truncated, info = env.step(0)
print(info["llq"])
```

The underlying command is `llvqm opt --json`. Schema version 1 contains
`schema_version`, `llq`, `gate_names`, `qubits`, `gates`, and `outputs`.
Each gate has a `name`, canonical angle strings in `angles`, and zero-based
indices into `qubits` in `wires`. `outputs` lists the measured wires in
public output order. `gate_names` defines the vocabulary's order.

## Episode contract

- `reset(seed=...)` chooses a circuit from the constructor's list. Pass
  `options={"circuit_index": i}` to evaluate a specific input.
- Action 0 stops the episode. Actions 1 and above match the constructor's
  ordered `passes` list. The default list contains `cancel-x`. Every action
  that applies a pass uses the Lean standard registry.
- The observation contains `gate_ids` of shape `(max_gates,)`, `wires` of
  shape `(max_gates, 3)`, and `metrics` in the order qubit count, gate
  count, two-qubit gate count, logical gate depth, remaining steps.
  All arrays use `int32`. Gate IDs and wire indices are one-based and
  zero marks padding. Defaults are 256 gates, 32 qubits, and 8 pass
  applications. Inputs outside the configured observation capacity fail.
- The default cost is total gate count plus twice the two-qubit gate count
  plus logical gate depth. Depth counts dependent gate layers on the wires.
  Global phase gates contribute to gate count and terminal measurements
  are represented in the readout. A pass earns the reduction in cost
  minus 0.1. `CostWeights` configures the coefficients and penalty.
- Stop returns zero reward and sets `terminated`. Exhausting the pass
  budget sets `truncated`. Reset starts the next episode in both cases.
  `info` carries the circuit index, canonical LLQ, cost, and applied pass.

The independent [Python workflow](../.github/workflows/python.yml) checks
the optimizer protocol and Gymnasium episode contract in a network-isolated
process. It also runs the certified corpus regression in a separate virtual
environment with the Python standard library.

## Pass-ordering pilot

The [pilot experiment](../experiments/pass-ordering/README.md) explicitly
enables `cancel-x` and `cancel-cx` and gives each rollout two pass
applications. It learns a linear policy from Gymnasium rewards and compares
it with the two fixed orders on held-out circuit patterns. The offline CI
suite runs a small version twice and compares both results after removing
timing measurements.

The pilot draws unique canonical LLQ circuits across training and evaluation.
Larger per-category samples vary the register widths to provide more distinct
placements while retaining the same width and gate-count distribution in both splits.

The [complex-circuit experiment](../experiments/pass-ordering-complex/README.md)
adds `cancel-ccx` and evaluates a learned four-pass schedule on Shor order
finding for 21 and inverse QFT. It compares all fixed permutations with
greedy scheduling and exhaustive search under the same pass budget.
