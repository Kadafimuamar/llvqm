"""Static Shor order finding, inverse QFT, and reversible benchmark padding."""

from dataclasses import dataclass
from math import gcd

import numpy as np

from .client import Gate


@dataclass(frozen=True)
class Benchmark:
    name: str
    qubits: int
    gates: tuple[Gate, ...]
    outputs: tuple[int, ...]

    @property
    def llq(self) -> str:
        declarations = [f"qubit q{i}" for i in range(self.qubits)]
        gates = [" ".join(("gate", gate.name, *gate.angles, *(f"q{i}" for i in gate.wires)))
                 for gate in self.gates]
        outputs = [f"measure q{i}" for i in self.outputs]
        return "\n".join(["llq 1", *declarations, *gates, *outputs, ""])


def _gate(name, *wires, angle=None):
    return Gate(name, () if angle is None else (angle,), wires)


def inverse_qft(wires):
    gates = [_gate("swap", first, last)
             for first, last in zip(wires[:len(wires) // 2], reversed(wires))]
    for j, target in enumerate(wires):
        gates.extend(_gate("cp", target, wires[k], angle=f"-pi/{1 << (j - k)}") for k in range(j))
        gates.append(_gate("h", target))
    return gates


def _controlled_transposition(start, end, phase, work, scratch):
    """Swap two work basis states along a Gray path, controlled by phase."""
    path = [start]
    for bit in range(len(work)):
        if (start ^ end) & (1 << bit):
            path.append(path[-1] ^ (1 << bit))
    edges = list(zip(path, path[1:]))
    gates = []
    for left, right in edges + edges[-2::-1]:
        target = (left ^ right).bit_length() - 1
        negative = [_gate("x", q) for i, q in enumerate(work) if i != target and not (left >> i) & 1]
        controls = [phase, *(q for i, q in enumerate(work) if i != target)]
        ladder = [_gate("ccx", controls[0], controls[1], scratch[0])]
        ladder.extend(_gate("ccx", wire, src, dest)
                      for wire, src, dest in zip(controls[2:-1], scratch[:-1], scratch[1:], strict=True))
        gates.extend([*negative, *ladder, _gate("ccx", controls[-1], scratch[-1], work[target]),
                      *reversed(ladder), *reversed(negative)])
    return gates


def modular_multiply_21(multiplier, phase, work, scratch):
    """Implement the full five-bit modular permutation, including unused states."""
    if gcd(multiplier, 21) != 1:
        raise ValueError("A modular multiplier must be coprime to 21")
    perm = [(multiplier * value) % 21 if value < 21 else value for value in range(32)]
    seen = set()
    gates = []
    for first in range(32):
        if first in seen:
            continue
        seen.add(first)
        value = perm[first]
        while value != first:
            gates.extend(_controlled_transposition(first, value, phase, work, scratch))
            seen.add(value)
            value = perm[value]
    return gates


def shor_21():
    """Order finding for a=2 modulo 21 with a full residue register and clean ancillas."""
    phase_bits = 9
    phase = tuple(range(phase_bits))
    work = tuple(range(phase_bits, phase_bits + 5))
    scratch = tuple(range(phase_bits + 5, phase_bits + 8))
    gates = [_gate("x", work[0]), *(_gate("h", q) for q in phase)]
    for power, control in enumerate(phase):
        gates.extend(modular_multiply_21(pow(2, 1 << power, 21), control, work, scratch))
    gates.extend(inverse_qft(phase))
    return Benchmark("shor-21-clean", phase_bits + 8, tuple(gates), phase)


def _nested_identity(wires, recipe):
    """Wrap the central matching pair in involutions, from inside to outside."""
    gate_by_code = {"X": _gate("x", wires[0]), "C": _gate("cx", *wires[:2]),
                    "T": _gate("ccx", *wires)}
    sequence = [gate_by_code[code] for code in recipe]
    return [*reversed(sequence), *sequence]


def padded(base, name, recipes, blocks, rng):
    """Insert independently chosen identities immediately before distinct gate boundaries."""
    anchors = [index for index, gate in enumerate(base.gates) if gate.name not in ("x", "cx", "ccx")]
    insertion = {}
    for block, slot in enumerate(rng.choice(anchors, size=blocks, replace=False)):
        wires = tuple(map(int, rng.choice(base.qubits, size=3, replace=False)))
        insertion[int(slot)] = _nested_identity(wires, recipes[block % len(recipes)])
    gates = tuple(g for index, original in enumerate(base.gates)
                  for g in (*insertion.get(index, ()), original))
    return Benchmark(name, base.qubits, gates, base.outputs)


def training_benchmarks(seed):
    rng = np.random.default_rng(seed)
    wires = tuple(range(12))
    # Rotations and nearest-neighbor interactions on a ring, independent of
    # the QFT and modular-arithmetic circuits used in evaluation.
    interactions = [_gate("cz", a, b) for a, b in zip(wires, wires[1:] + wires[:1], strict=True)]
    gates = []
    for _ in range(7):
        gates.extend(_gate("rx", q, angle="pi/4") for q in wires)
        gates.extend(interactions)
        gates.extend(_gate("rz", q, angle="pi/8") for q in wires)
    base = Benchmark("training-spin-ring", len(wires), tuple(gates), wires)
    recipes = (("XCT", "CTX"), ("XTC", "TXC"), ("CXT", "XTC"),
               ("CTX", "TCX"), ("TXC", "XCT"), ("TCX", "CXT"))
    return [padded(base, f"train-{index}", (main, main, decoy), 30, rng)
            for index, (main, decoy) in enumerate(recipes)]


def evaluation_benchmarks(seed):
    rng = np.random.default_rng(seed)
    shor = shor_21()
    wires = tuple(range(12))
    qft = Benchmark("qft-12-clean", len(wires), tuple(inverse_qft(wires)), wires)
    return [shor,
            padded(shor, "shor-21-padded-a", ("CTXC", "CTXC", "XCXT"), 44, rng),
            padded(shor, "shor-21-padded-b", ("TXCT", "TXCT", "CXTC"), 44, rng),
            qft,
            padded(qft, "qft-12-padded", ("XTCX", "XTCX", "TCXT"), 44, rng)]
