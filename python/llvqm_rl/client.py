"""Run the Lean optimizer and decode its versioned circuit output."""

import json
import os
import subprocess
from collections.abc import Sequence
from dataclasses import dataclass
from functools import cached_property


class LLVQMError(RuntimeError):
    """The Lean CLI rejected an input or failed to return its documented output."""


@dataclass(frozen=True)
class Gate:
    name: str
    angles: tuple[str, ...]
    wires: tuple[int, ...]


@dataclass(frozen=True)
class CircuitMetrics:
    gates: int
    two_qubit_gates: int
    depth: int


@dataclass(frozen=True)
class Circuit:
    llq: str
    gate_names: tuple[str, ...]
    qubits: tuple[str, ...]
    gates: tuple[Gate, ...]
    outputs: tuple[int, ...]

    @cached_property
    def metrics(self) -> CircuitMetrics:
        """Count gates and compute logical gate depth before terminal readout."""
        wire_depths = [0] * len(self.qubits)
        two_qubit_gates = 0
        for gate in self.gates:
            two_qubit_gates += len(gate.wires) == 2
            if gate.wires:
                level = 1 + max(wire_depths[wire] for wire in gate.wires)
                for wire in gate.wires:
                    wire_depths[wire] = level
        return CircuitMetrics(len(self.gates), two_qubit_gates, max(wire_depths, default=0))


class LLVQMClient:
    """Use the registered Lean passes through the LLVQM CLI."""

    def __init__(self, executable: str | os.PathLike[str] | None = None, *, timeout: float = 30):
        self.executable = os.fspath(executable) if executable is not None else os.getenv("LLVQM_CLI", "llvqm")
        self.timeout = timeout

    def _run(self, *args: str, source: str | None = None) -> str:
        try:
            result = subprocess.run(
                [self.executable, *args], input=source, encoding="utf-8",
                capture_output=True, timeout=self.timeout,
            )
        except (OSError, subprocess.TimeoutExpired) as error:
            raise LLVQMError(f"Cannot run {self.executable}: {error}") from error
        if result.returncode:
            raise LLVQMError(result.stderr.strip() or f"llvqm exited with status {result.returncode}")
        return result.stdout

    @cached_property
    def version(self) -> str:
        """Version information from the compiled optimizer."""
        return self._run("--version").strip()

    @cached_property
    def passes(self) -> tuple[str, ...]:
        """Names accepted by this executable's standard pass registry."""
        return tuple(self._run("opt", "--print-passes").splitlines())

    def optimize(self, source: str, passes: Sequence[str] = ()) -> Circuit:
        """Check LLQ and apply the given passes in order, verifying each result."""
        args = ["opt", "--json", "--verify-each"]
        if passes:
            for name in passes:
                if name not in self.passes:
                    raise ValueError(f"Unknown LLQ pass {name!r}")
            args.append("--passes=" + ",".join(passes))
        output = self._run(*args, "-", source=source)
        try:
            data = json.loads(output)
            if data["schema_version"] != 1:
                raise LLVQMError(f"Unsupported optimizer schema {data['schema_version']!r}")
            return Circuit(
                data["llq"], tuple(data["gate_names"]), tuple(data["qubits"]),
                tuple(Gate(gate["name"], tuple(gate["angles"]), tuple(gate["wires"]))
                      for gate in data["gates"]),
                tuple(data["outputs"]),
            )
        except (ValueError, TypeError, KeyError) as error:
            raise LLVQMError("Invalid optimizer JSON") from error
