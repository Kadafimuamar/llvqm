"""Learn pass schedules on large circuits and compare them with exact search."""

import argparse
import hashlib
import json
import platform
import shlex
import shutil
import sys
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from time import perf_counter_ns

import gymnasium
import numpy as np

from .benchmarks import evaluation_benchmarks, training_benchmarks
from .client import LLVQMClient
from .environment import CostWeights, PassOrderEnv


PASSES = ("cancel-x", "cancel-cx", "cancel-ccx")
OPERATORS = ("x", "cx", "ccx")
BUDGET = 4
COST = CostWeights()
LEARNING_RATE = 0.08
REWARD_SCALE = 128
FEATURES = 1 + 4 * len(PASSES)


class _TrainingClient(LLVQMClient):
    """Memoize verified optimizer transitions during repeated training episodes."""

    @lru_cache(maxsize=512)
    def optimize(self, source, passes=()):
        return super().optimize(source, passes)


def _environment(cases, client):
    return PassOrderEnv(
        [case.llq for case in cases], client=client, passes=PASSES, max_steps=BUDGET, weights=COST,
        max_gates=max(len(case.gates) for case in cases), max_qubits=max(case.qubits for case in cases),
    )


def _signals(observation, operator_ids):
    count = int(observation["metrics"][1])
    if count == 0:
        return np.zeros(len(PASSES), dtype=int), np.zeros(len(PASSES), dtype=int)
    gates = observation["gate_ids"][:count]
    wires = observation["wires"][:count]
    equal = (gates[1:] == gates[:-1]) & np.all(wires[1:] == wires[:-1], axis=1)
    starts = np.r_[0, 1 + np.flatnonzero(~equal)]
    lengths = np.diff(np.r_[starts, count])
    kinds = gates[starts]
    positions = wires[starts]
    bridged = ((kinds[:-2] == kinds[2:]) & np.all(positions[:-2] == positions[2:], axis=1)
               & (kinds[1:-1] != kinds[:-2]) & (lengths[1:-1] % 2 == 0)
               & np.isin(kinds[:-2], operator_ids))
    pairs = np.array([np.sum(lengths[kinds == kind] // 2) for kind in operator_ids])
    bridges = np.array([np.count_nonzero(bridged & (kinds[1:-1] == kind)) for kind in operator_ids])
    return pairs, bridges


def _available(pairs):
    return [0, *(int(i) + 1 for i in np.flatnonzero(pairs))]


def _features(pairs, bridges):
    return np.concatenate((
        [1.0], pairs / max(1, pairs.sum()), bridges / max(1, bridges.sum()),
        pairs > 0, np.minimum(np.log1p(pairs) / 5, 1.0),
    ))


def _learn(env, operator_ids, seed, episodes):
    circuit_seed, action_seed = np.random.SeedSequence(seed).generate_state(2)
    rng = np.random.default_rng(action_seed)
    weights = np.zeros((BUDGET, len(PASSES) + 1, FEATURES))
    returns = []
    for episode in range(episodes):
        observation, _ = env.reset(seed=int(circuit_seed) if episode == 0 else None)
        epsilon = max(0.15, 0.8 * (1 - episode / episodes))
        total_reward = 0.0
        while True:
            remaining = int(observation["metrics"][-1])
            pairs, bridges = _signals(observation, operator_ids)
            features = _features(pairs, bridges)
            available = _available(pairs)
            values = weights[remaining - 1] @ features
            if rng.random() < epsilon:
                action = int(rng.choice(available))
            else:
                action = max(available, key=lambda a: values[a])
            observation, reward, terminated, truncated, _ = env.step(action)
            total_reward += reward
            target = reward / REWARD_SCALE
            if not (terminated or truncated):
                next_pairs, next_bridges = _signals(observation, operator_ids)
                next_values = weights[remaining - 2] @ _features(next_pairs, next_bridges)
                target += max(next_values[a] for a in _available(next_pairs))
            weights[remaining - 1, action] += LEARNING_RATE * (target - values[action]) * features
            if terminated or truncated:
                break
        returns.append(total_reward)
    return weights, float(np.mean(returns))


def _fixed(order, pairs, history):
    available = _available(pairs)
    start = (order.index(history[-1]) + 1) % len(order) if history else 0
    return next((action for action in order[start:] + order[:start] if action in available), 0)


def _greedy(client, pairs, info):
    best = (info["cost"], 0)
    for action in _available(pairs)[1:]:
        result = client.optimize(info["llq"], (PASSES[action - 1],))
        best = min(best, (COST.score(result.metrics) + COST.pass_penalty, action))
    return best[1]


def _rollout(env, case_index, operator_ids, choose):
    observation, info = env.reset(options={"circuit_index": case_index})
    selected = []
    reward = 0.0
    start = perf_counter_ns()
    while True:
        remaining = int(observation["metrics"][-1])
        pairs, bridges = _signals(observation, operator_ids)
        action = choose(remaining, pairs, bridges, selected, info)
        observation, value, terminated, truncated, info = env.step(action)
        reward += value
        if action:
            selected.append(action)
        if terminated or truncated:
            break
    elapsed_ms = (perf_counter_ns() - start) / 1_000_000
    _, gates, two_qubit, depth, _ = map(int, observation["metrics"])
    return {
        "cost": info["cost"], "gates": gates, "two_qubit_gates": two_qubit, "depth": depth,
        "passes": [PASSES[action - 1] for action in selected], "reward": reward, "elapsed_ms": elapsed_ms,
    }


def _oracle(client, source):
    """Explore distinct checked LLQ states to the same pass budget."""
    initial = client.optimize(source)
    frontier = [(initial, ())]
    visited = {initial.llq}
    best = (COST.score(initial.metrics), 0, ())
    calls = 0
    for _ in range(BUDGET):
        next_frontier = []
        for circuit, schedule in frontier:
            for name in PASSES:
                result = client.optimize(circuit.llq, (name,))
                calls += 1
                if result.llq in visited:
                    continue
                visited.add(result.llq)
                updated = (*schedule, name)
                best = min(best, (COST.score(result.metrics), len(updated), updated))
                next_frontier.append((result, updated))
        frontier = next_frontier
    return {"cost": best[0], "passes": best[2], "optimizer_calls": calls, "states": len(visited)}


def _learned(weights, remaining, pairs, bridges):
    values = weights[remaining - 1] @ _features(pairs, bridges)
    return max(_available(pairs), key=lambda action: values[action])


def run_complex_experiment(client, dataset_seed, seeds, episodes):
    training_cases = training_benchmarks(dataset_seed)
    evaluation_cases = evaluation_benchmarks(dataset_seed + 1)
    train = _environment(training_cases, _TrainingClient(client.executable, timeout=client.timeout))
    evaluation = _environment(evaluation_cases, client)
    operator_ids = [train.gate_names.index(name) + 1 for name in OPERATORS]
    policies = {"stop": lambda *_: 0,
                "greedy": lambda _remaining, pairs, _bridges, _history, info: _greedy(client, pairs, info)}
    for order in permutations(range(1, len(PASSES) + 1)):
        label = "fixed-" + "-".join(OPERATORS[action - 1] for action in order)
        policies[label] = lambda _, pairs, _bridges, history, _info, order=order: _fixed(order, pairs, history)

    training = {}
    for seed in seeds:
        weights, mean_return = _learn(train, operator_ids, seed, episodes)
        training[str(seed)] = {"mean_return": mean_return, "weights": weights.tolist()}
        policies[f"learned-{seed}"] = (
            lambda remaining, pairs, bridges, _history, _info, weights=weights:
                _learned(weights, remaining, pairs, bridges)
        )

    rows = {}
    for index, case in enumerate(evaluation_cases):
        rows[case.name] = {
            "qubits": case.qubits, "input_gates": len(case.gates),
            "sha256": hashlib.sha256(case.llq.encode()).hexdigest(),
            "oracle": _oracle(client, case.llq),
            "runs": {name: _rollout(evaluation, index, operator_ids, choose)
                     for name, choose in policies.items()},
        }
    return {
        "schema_version": 1,
        "configuration": {"dataset_seed": dataset_seed, "evaluation_seed": dataset_seed + 1,
                          "training_seeds": seeds, "episodes": episodes, "budget": BUDGET,
                          "passes": PASSES, "learning_rate": LEARNING_RATE, "reward_scale": REWARD_SCALE,
                          "cost": "gate_count + 2 * two_qubit_gate_count + depth",
                          "pass_penalty": COST.pass_penalty,
                          "greedy": "lowest checked one-step cost including the pass penalty"},
        "runtime": {"optimizer": client.version, "python": platform.python_version(), "numpy": np.__version__,
                    "gymnasium": gymnasium.__version__, "platform": platform.platform()},
        "training_inputs": {case.name: hashlib.sha256(case.llq.encode()).hexdigest() for case in training_cases},
        "training": training,
        "evaluation": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dataset-seed", type=int, default=1729)
    parser.add_argument("--training-seeds", type=int, nargs="+", default=[11, 22, 33])
    parser.add_argument("--episodes", type=int, default=512)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.episodes < 1 or min(args.dataset_seed, *args.training_seeds) < 0:
        parser.error("Episodes must be positive and seeds must be nonnegative")
    if len(args.training_seeds) != len(set(args.training_seeds)):
        parser.error("Training seeds must be distinct")
    client = LLVQMClient()
    result = run_complex_experiment(client, args.dataset_seed, args.training_seeds, args.episodes)
    executable = Path(shutil.which(client.executable) or client.executable)
    with executable.open("rb") as binary:
        result["runtime"]["optimizer_sha256"] = hashlib.file_digest(binary, "sha256").hexdigest()
    result["command"] = shlex.join(["python", "-m", "llvqm_rl.complex_experiment", *sys.argv[1:]])
    content = json.dumps(result, indent=2, allow_nan=False) + "\n"
    if args.output is None:
        sys.stdout.write(content)
    else:
        args.output.write_text(content, encoding="utf-8")


if __name__ == "__main__":
    main()
