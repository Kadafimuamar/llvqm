"""A bounded, reproducible episode for choosing the order of certified passes."""

from collections.abc import Sequence
from dataclasses import dataclass
from math import isfinite
from operator import index

import gymnasium as gym
import numpy as np
from gymnasium import spaces
from gymnasium.error import ResetNeeded

from .client import Circuit, CircuitMetrics, LLVQMClient, LLVQMError


@dataclass(frozen=True)
class CostWeights:
    gates: float = 1.0
    two_qubit_gates: float = 2.0
    depth: float = 1.0
    pass_penalty: float = 0.1

    def __post_init__(self):
        if not all(isfinite(x) and x >= 0 for x in (self.gates, self.two_qubit_gates, self.depth, self.pass_penalty)):
            raise ValueError("Cost weights and the pass penalty must be finite and nonnegative")

    def score(self, metrics: CircuitMetrics) -> float:
        cost = (self.gates * metrics.gates + self.two_qubit_gates * metrics.two_qubit_gates
                + self.depth * metrics.depth)
        if not isfinite(cost):
            raise ValueError("Circuit cost exceeds floating-point range")
        return cost


class PassOrderEnv(gym.Env):
    """Choose registered passes for one LLQ circuit per episode."""

    def __init__(
        self,
        sources: Sequence[str],
        *,
        client: LLVQMClient | None = None,
        passes: Sequence[str] = ("cancel-x",),
        max_steps: int = 8,
        max_gates: int = 256,
        max_qubits: int = 32,
        weights: CostWeights = CostWeights(),
    ):
        if not sources:
            raise ValueError("At least one LLQ circuit is required")
        if not all(type(cap) is int and 0 < cap < 2**31 for cap in (max_steps, max_gates, max_qubits)):
            raise ValueError("Episode and observation limits must be positive 32-bit integers")
        self.client = client if client is not None else LLVQMClient()
        self.passes = tuple(passes)
        if len(set(self.passes)) != len(self.passes) or any(name not in self.client.passes for name in self.passes):
            raise ValueError("Actions must name distinct passes in the Lean standard registry")
        self.max_steps = max_steps
        self.max_gates = max_gates
        self.max_qubits = max_qubits
        self.weights = weights
        self._circuits = tuple(self.client.optimize(source) for source in sources)
        self.gate_names = self._circuits[0].gate_names
        self._gate_ids = {name: i for i, name in enumerate(self.gate_names, 1)}
        for circuit in self._circuits:
            self._check_bounds(circuit)
            self.weights.score(circuit.metrics)

        self.action_space = spaces.Discrete(len(self.passes) + 1)
        self.observation_space = spaces.Dict({
            "gate_ids": spaces.Box(0, len(self.gate_names), (max_gates,), dtype=np.int32),
            "wires": spaces.Box(0, max_qubits, (max_gates, 3), dtype=np.int32),
            "metrics": spaces.Box(
                np.zeros(5, dtype=np.int32),
                np.array([max_qubits, max_gates, max_gates, max_gates, max_steps], dtype=np.int32),
                dtype=np.int32,
            ),
        })
        self._current = None
        self._circuit_index = 0
        self._remaining = 0

    def _check_bounds(self, circuit: Circuit):
        if len(circuit.qubits) > self.max_qubits or len(circuit.gates) > self.max_gates:
            raise ValueError("LLQ circuit exceeds the observation capacity")
        if circuit.gate_names != self.gate_names or any(len(gate.wires) > 3 for gate in circuit.gates):
            raise LLVQMError("The optimizer returned a different gate vocabulary or arity")

    def _observe(self, circuit: Circuit, applied: str | None):
        gate_ids = np.zeros(self.max_gates, dtype=np.int32)
        wires = np.zeros((self.max_gates, 3), dtype=np.int32)
        for row, gate in enumerate(circuit.gates):
            gate_ids[row] = self._gate_ids[gate.name]
            wires[row, :len(gate.wires)] = [wire + 1 for wire in gate.wires]
        metrics = circuit.metrics
        observation = {
            "gate_ids": gate_ids,
            "wires": wires,
            "metrics": np.array([len(circuit.qubits), metrics.gates, metrics.two_qubit_gates,
                                 metrics.depth, self._remaining], dtype=np.int32),
        }
        info = {"circuit_index": self._circuit_index, "llq": circuit.llq,
                "cost": self.weights.score(metrics), "pass": applied}
        return observation, info

    def reset(self, *, seed=None, options=None):
        super().reset(seed=seed)
        if options is not None and "circuit_index" in options:
            selected = index(options["circuit_index"])
            if not 0 <= selected < len(self._circuits):
                raise ValueError("Circuit index is out of range")
        else:
            selected = int(self.np_random.integers(len(self._circuits)))
        self._circuit_index = selected
        self._remaining = self.max_steps
        self._current = self._circuits[selected]
        return self._observe(self._current, None)

    def step(self, action):
        if self._current is None:
            raise ResetNeeded("Reset the environment before taking a step")
        if not self.action_space.contains(action):
            raise ValueError(f"Invalid pass action {action!r}")
        current = self._current
        if action == 0:
            self._current = None
            observation, info = self._observe(current, None)
            return observation, 0.0, True, False, info

        applied = self.passes[int(action) - 1]
        result = self.client.optimize(current.llq, (applied,))
        self._check_bounds(result)
        reward = self.weights.score(current.metrics) - self.weights.score(result.metrics) - self.weights.pass_penalty
        if not isfinite(reward):
            raise ValueError("Step reward exceeds floating-point range")
        self._remaining -= 1
        truncated = self._remaining == 0
        self._current = None if truncated else result
        observation, info = self._observe(result, applied)
        return observation, reward, False, truncated, info
