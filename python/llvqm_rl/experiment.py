"""Train and compare a two-pass policy on disjoint circuit patterns."""

import argparse
import hashlib
import json
import platform
import shlex
import shutil
import sys
from dataclasses import asdict, dataclass
from itertools import groupby, product
from math import isfinite
from pathlib import Path
from statistics import fmean, median
from time import perf_counter_ns

import gymnasium
import numpy as np

from .client import LLVQMClient
from .corpus import PATTERNS, make_corpus
from .environment import CostWeights, PassOrderEnv


PASSES = ("cancel-x", "cancel-cx")
PASS_BUDGET = 2
COST = CostWeights()
REWARD_SCALE = 32.0
FEATURES_PER_STEP = 8


@dataclass(frozen=True)
class ExperimentConfig:
    dataset_seed: int = 1729
    training_seeds: tuple[int, ...] = (11, 22, 33)
    per_category: int = 12
    episodes: int = 384
    learning_rate: float = 0.05

    def __post_init__(self):
        if self.per_category < 1 or self.episodes < 1:
            raise ValueError("Per-category size and episode count must be positive")
        if self.dataset_seed < 0 or not self.training_seeds or any(seed < 0 for seed in self.training_seeds):
            raise ValueError("Dataset and training seeds must be nonnegative")
        if len(set(self.training_seeds)) != len(self.training_seeds):
            raise ValueError("Training seeds must be distinct")
        if not isfinite(self.learning_rate) or self.learning_rate <= 0:
            raise ValueError("Learning rate must be finite and positive")


def _features(observation, x_id, cx_id):
    _, gates, _, _, remaining = map(int, observation["metrics"])
    gate_ids = observation["gate_ids"][:gates]
    wires = observation["wires"][:gates]
    ordered = ((int(gate), tuple(wire)) for gate, wire in zip(gate_ids, wires, strict=True))
    runs = [(key, sum(1 for _ in group)) for key, group in groupby(ordered)]
    pairs = {x_id: 0, cx_id: 0}
    bridges = {x_id: 0, cx_id: 0}
    for (gate, _), length in runs:
        if gate in pairs:
            pairs[gate] += length // 2
    for (before, _), (middle, length), (after, _) in zip(runs, runs[1:], runs[2:]):
        if (before == after and before[0] in pairs and middle[0] in pairs
                and before[0] != middle[0] and length % 2 == 0):
            bridges[middle[0]] += 1

    # A separate set of weights for each remaining step lets the policy learn
    # when a setup action is worth taking and when to take an immediate gain.
    values = [1.0, gates / 16, pairs[x_id] / 8, pairs[cx_id] / 8,
              bridges[x_id] / 4, bridges[cx_id] / 4, pairs[x_id] > 0, pairs[cx_id] > 0]
    features = np.zeros(PASS_BUDGET * FEATURES_PER_STEP, dtype=np.float64)
    start = (remaining - 1) * FEATURES_PER_STEP
    features[start:start + FEATURES_PER_STEP] = values
    return features


def _train(env, feature_vector, seed, config):
    circuit_seed, action_seed = np.random.SeedSequence(seed).generate_state(2)
    rng = np.random.default_rng(action_seed)
    weights = np.zeros((env.action_space.n, PASS_BUDGET * FEATURES_PER_STEP), dtype=np.float64)
    returns = []
    for episode in range(config.episodes):
        observation, _ = env.reset(seed=int(circuit_seed) if episode == 0 else None)
        trajectory = []
        while True:
            features = feature_vector(observation)
            logits = weights @ features
            probabilities = np.exp(logits - np.max(logits))
            probabilities /= probabilities.sum()
            action = int(rng.choice(env.action_space.n, p=probabilities))
            observation, reward, terminated, truncated, _ = env.step(action)
            trajectory.append((features, probabilities, action, reward))
            if terminated or truncated:
                break

        # REINFORCE uses the undiscounted return from each visited state.
        # Scaling all returns by the same constant keeps the reward objective.
        update = np.zeros_like(weights)
        episode_return = 0.0
        for features, probabilities, action, reward in reversed(trajectory):
            episode_return += reward
            direction = -probabilities
            direction[action] += 1
            update += np.outer(direction, features) * (episode_return / REWARD_SCALE)
        weights += config.learning_rate * update
        returns.append(episode_return)
    return weights, fmean(returns)


def _evaluate(env, examples, choose):
    rows = []
    for index, example in enumerate(examples):
        observation, info = env.reset(options={"circuit_index": index})
        start = perf_counter_ns()
        total_reward = 0.0
        passes = []
        while True:
            observation, reward, terminated, truncated, info = env.step(choose(observation))
            total_reward += reward
            if info["pass"] is not None:
                passes.append(info["pass"])
            if terminated or truncated:
                break
        elapsed_ms = (perf_counter_ns() - start) / 1_000_000
        _, gates, two_qubit_gates, depth, _ = map(int, observation["metrics"])
        rows.append({
            "case": example.name, "cost": info["cost"], "gates": gates,
            "two_qubit_gates": two_qubit_gates, "depth": depth, "passes": passes,
            "reward": total_reward, "elapsed_ms": elapsed_ms,
        })
    return {
        "mean_cost": fmean(row["cost"] for row in rows),
        "mean_passes": fmean(len(row["passes"]) for row in rows),
        "median_elapsed_ms": median(row["elapsed_ms"] for row in rows),
        "cases": rows,
    }


def _best_cost(client, source, initial_cost):
    return min(
        initial_cost,
        *(COST.score(client.optimize(source, passes).metrics)
          for length in range(1, PASS_BUDGET + 1)
          for passes in product(PASSES, repeat=length)),
    )


def run_experiment(client: LLVQMClient, config: ExperimentConfig = ExperimentConfig()):
    corpus = make_corpus(config.dataset_seed, config.per_category)
    train = PassOrderEnv([case.source for case in corpus["train"]], client=client,
                         passes=PASSES, max_steps=PASS_BUDGET, weights=COST)
    evaluation = PassOrderEnv([case.source for case in corpus["evaluation"]], client=client,
                              passes=PASSES, max_steps=PASS_BUDGET, weights=COST)
    x_id = train.gate_names.index("x") + 1
    cx_id = train.gate_names.index("cx") + 1

    def feature_vector(observation):
        return _features(observation, x_id, cx_id)

    runs = {"stop": _evaluate(evaluation, corpus["evaluation"], lambda _: 0)}
    for order in [(1, 2), (2, 1)]:
        name = "_then_".join(PASSES[action - 1] for action in order)
        runs[name] = _evaluate(
            evaluation, corpus["evaluation"], lambda obs: order[PASS_BUDGET - int(obs["metrics"][-1])]
        )

    training = []
    for seed in config.training_seeds:
        weights, mean_return = _train(train, feature_vector, seed, config)
        training.append({"seed": seed, "policy_weights": weights.tolist(), "mean_training_return": mean_return})
        runs[f"learned-{seed}"] = _evaluate(
            evaluation, corpus["evaluation"], lambda obs: int(np.argmax(weights @ feature_vector(obs)))
        )
    oracle = [
        {"case": case.name, "cost": _best_cost(client, case.source, baseline["cost"])}
        for case, baseline in zip(corpus["evaluation"], runs["stop"]["cases"], strict=True)
    ]

    executable = Path(shutil.which(client.executable) or client.executable)
    with executable.open("rb") as binary:
        optimizer_hash = hashlib.file_digest(binary, "sha256").hexdigest()
    return {
        "schema_version": 1,
        "configuration": {
            **asdict(config), "pass_budget": PASS_BUDGET, "passes": PASSES, "cost_weights": asdict(COST),
            "algorithm": "linear-reinforce", "reward_scale": REWARD_SCALE, "patterns": PATTERNS,
        },
        "runtime": {
            "optimizer": client.version, "optimizer_sha256": optimizer_hash, "python": platform.python_version(),
            "numpy": np.__version__, "gymnasium": gymnasium.__version__, "platform": platform.platform(),
        },
        "corpus": {
            split: [{"case": case.name, "category": case.category,
                     "sha256": hashlib.sha256(case.source.encode("utf-8")).hexdigest()} for case in cases]
            for split, cases in corpus.items()
        },
        "training": training,
        "runs": runs,
        "oracle": {"mean_cost": fmean(row["cost"] for row in oracle), "cases": oracle},
    }


def main():
    defaults = ExperimentConfig()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dataset-seed", type=int, default=defaults.dataset_seed)
    parser.add_argument("--training-seeds", type=int, nargs="+", default=defaults.training_seeds)
    parser.add_argument("--per-category", type=int, default=defaults.per_category)
    parser.add_argument("--episodes", type=int, default=defaults.episodes)
    parser.add_argument("--learning-rate", type=float, default=defaults.learning_rate)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        config = ExperimentConfig(args.dataset_seed, tuple(args.training_seeds), args.per_category,
                                  args.episodes, args.learning_rate)
    except ValueError as error:
        parser.error(str(error))
    result = run_experiment(LLVQMClient(), config)
    result["command"] = shlex.join(["python", "-m", "llvqm_rl.experiment", *sys.argv[1:]])
    content = json.dumps(result, indent=2, allow_nan=False) + "\n"
    if args.output is None:
        sys.stdout.write(content)
    else:
        args.output.write_text(content, encoding="utf-8")


if __name__ == "__main__":
    main()
