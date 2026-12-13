"""Seeded training and held-out circuits for the two-pass experiment."""

from dataclasses import dataclass

import numpy as np


# X acts on the control wire of C so the two kinds of gate share a wire.
# Even runs cancel. Odd runs leave one gate and can surround another run.
PATTERNS = {
    "train": {
        "x-first": ("CXC", (1, 2, 1)),
        "cx-first": ("XCX", (1, 2, 1)),
        "tie": ("XC", (2, 2)),
        "stop": ("XCX", (1, 1, 1)),
    },
    "evaluation": {
        "x-first": ("CXCXC", (1, 2, 2, 2, 1)),
        "cx-first": ("XCXCX", (1, 2, 2, 2, 1)),
        "tie": ("XCXC", (2, 2, 2, 2)),
        "stop": ("XCXCX", (1, 1, 1, 1, 1)),
    },
}


@dataclass(frozen=True)
class Example:
    name: str
    category: str
    source: str


def _source(pattern, base_runs, category, width, gate_count, rng):
    control, target, spectator = map(int, rng.permutation(width)[:3])
    names = {"X": f"gate x q{control}", "C": f"gate cx q{control} q{target}"}
    runs = list(base_runs)
    padding = gate_count - sum(runs)
    if category != "stop":
        # Vary run lengths without changing the parity that defines the pattern.
        for run in rng.integers(len(runs), size=padding // 2):
            runs[run] += 2
        padding = 0

    gates = [names[kind] for kind, count in zip(pattern, runs, strict=True) for _ in range(count)]
    gates.extend([f"gate h q{spectator}"] * padding)
    outputs = [f"measure q{wire}" for wire in rng.permutation([control, target])]
    return "\n".join(["llq 1", *(f"qubit q{i}" for i in range(width)), *gates, *outputs, ""])


def make_corpus(seed: int, per_category: int) -> dict[str, list[Example]]:
    """Partition by gate pattern and draw distinct canonical LLQ circuits."""
    seeds = np.random.SeedSequence(seed).spawn(len(PATTERNS))
    corpus = {}
    seen = set()
    for (split, patterns), split_seed in zip(PATTERNS.items(), seeds, strict=True):
        rng = np.random.default_rng(split_seed)
        examples = []
        for category, (pattern, runs) in patterns.items():
            for sample in range(per_category):
                # Both splits have the same width and gate-count distribution.
                # Larger samples use wider registers to provide more placements.
                width = 3 + sample % 3 + (sample // 12).bit_length()
                gate_count = 8 + 2 * (sample % 4)
                for _ in range(128):
                    source = _source(pattern, runs, category, width, gate_count, rng)
                    if source not in seen:
                        break
                else:
                    raise ValueError(f"Could not draw a distinct circuit for {split}/{category}/{sample}")
                seen.add(source)
                examples.append(Example(f"{split}/{category}/{sample}", category, source))
        corpus[split] = examples
    return corpus
