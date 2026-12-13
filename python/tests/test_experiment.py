import json
import subprocess
import sys
import unittest
from collections import Counter
from copy import deepcopy
from itertools import groupby

from llvqm_rl.corpus import make_corpus


def _patterns(cases):
    patterns = set()
    for case in cases:
        gates = [line.split()[1] for line in case.source.splitlines() if line.startswith(("gate x ", "gate cx "))]
        patterns.add(tuple(kind for kind, _ in groupby(gates)))
    return patterns


def _without_timings(report):
    result = deepcopy(report)
    for run in result["runs"].values():
        del run["median_elapsed_ms"]
        for case in run["cases"]:
            del case["elapsed_ms"]
    return result


class PilotExperiment(unittest.TestCase):
    def test_seeded_corpus_holds_out_patterns(self):
        corpus = make_corpus(1729, 12)
        self.assertEqual(corpus, make_corpus(1729, 12))
        self.assertTrue(_patterns(corpus["train"]).isdisjoint(_patterns(corpus["evaluation"])))
        expected = {"x-first": 12, "cx-first": 12, "tie": 12, "stop": 12}
        for cases in corpus.values():
            self.assertEqual(Counter(case.category for case in cases), expected)

    def test_larger_corpus_has_unique_canonical_inputs(self):
        corpus = make_corpus(1729, 100)
        cases = [case for split in corpus.values() for case in split]
        self.assertEqual(len(cases), 800)
        self.assertEqual(len({case.source for case in cases}), 800)
        shapes = [
            Counter((case.source.count("\nqubit "), case.source.count("\ngate ")) for case in split)
            for split in corpus.values()
        ]
        self.assertEqual(shapes[0], shapes[1])

    def test_short_offline_experiment_is_reproducible(self):
        command = [
            sys.executable, "-m", "llvqm_rl.experiment",
            "--episodes", "12", "--per-category", "1", "--training-seeds", "11",
        ]
        first, second = [json.loads(subprocess.check_output(command)) for _ in range(2)]
        self.assertEqual(_without_timings(first), _without_timings(second))

        runs = first["runs"]
        x_first = runs["cancel-x_then_cancel-cx"]["cases"]
        cx_first = runs["cancel-cx_then_cancel-x"]["cases"]
        self.assertLess(x_first[0]["cost"], cx_first[0]["cost"])
        self.assertLess(cx_first[1]["cost"], x_first[1]["cost"])
        self.assertEqual(x_first[2]["cost"], cx_first[2]["cost"])
        stop = runs["stop"]["cases"][3]
        self.assertEqual(stop["cost"], x_first[3]["cost"])
        self.assertGreater(stop["reward"], x_first[3]["reward"])
        for run in runs.values():
            for row, oracle in zip(run["cases"], first["oracle"]["cases"], strict=True):
                self.assertEqual(row["case"], oracle["case"])
                self.assertGreaterEqual(row["cost"], oracle["cost"])
                self.assertLessEqual(len(row["passes"]), 2)
        self.assertTrue(any(value for row in first["training"][0]["policy_weights"] for value in row))


if __name__ == "__main__":
    unittest.main()
