import unittest

import numpy as np

from llvqm_rl.benchmarks import Benchmark, evaluation_benchmarks, modular_multiply_21, padded, training_benchmarks
from llvqm_rl.client import Gate, LLVQMClient
from llvqm_rl.complex_experiment import _environment, _greedy, _oracle, _signals


class ComplexExperiment(unittest.TestCase):
    def test_training_substrate_is_disjoint_from_evaluation_families(self):
        training = training_benchmarks(1729)
        evaluation = evaluation_benchmarks(1730)
        self.assertEqual(len(training), 6)
        self.assertEqual({len(case.gates) for case in training}, {432})
        training_gates = {gate.name for case in training for gate in case.gates}
        self.assertEqual(training_gates, {"rx", "rz", "cz", "x", "cx", "ccx"})
        for case in evaluation:
            with self.subTest(case=case.name):
                self.assertIn("cp", {gate.name for gate in case.gates})

    def test_controlled_modular_multiplication_on_every_work_basis_state(self):
        for multiplier in (2, 4, 16):
            gates = modular_multiply_21(multiplier, 0, (1, 2, 3, 4, 5), (6, 7, 8))
            for value in range(32):
                for enabled in (0, 1):
                    state = (value << 1) | enabled
                    for gate in gates:
                        self.assertIn(gate.name, ("x", "ccx"))
                        if all((state >> wire) & 1 for wire in gate.wires[:-1]):
                            state ^= 1 << gate.wires[-1]
                    expected = multiplier * value % 21 if enabled and value < 21 else value
                    with self.subTest(multiplier=multiplier, value=value, enabled=enabled):
                        # Also checks that the control and three zero ancillas are restored.
                        self.assertEqual(state, (expected << 1) | enabled)

    def test_four_layer_identity_exposes_new_actions(self):
        base = Benchmark("toy", 3, (Gate("h", (), (2,)),), (2,))
        case = padded(base, "padded", ("XCTC",), 1, np.random.default_rng(42))
        identity = case.gates[:-1]
        self.assertEqual(identity, identity[::-1])
        client = LLVQMClient()
        env = _environment([case], client)
        operator_ids = [env.gate_names.index(name) + 1 for name in ("x", "cx", "ccx")]
        schedule = ("cancel-x", "cancel-cx", "cancel-ccx", "cancel-cx")
        self.assertEqual(client.optimize(case.llq, schedule).llq, base.llq)
        oracle = _oracle(client, case.llq)
        self.assertEqual(oracle["cost"], 2)
        self.assertEqual(oracle["passes"], schedule)

        observation, _ = env.reset(seed=42)
        for step, action in enumerate((1, 2, 3, 2)):
            pairs, bridges = _signals(observation, operator_ids)
            self.assertEqual(pairs.tolist(), [int(a == action) for a in (1, 2, 3)])
            self.assertEqual(bridges[action - 1], int(step < 3))
            observation, _, _, _, _ = env.step(action)

    def test_greedy_compares_checked_reductions_including_cascading_pairs(self):
        cx = Gate("cx", (), (0, 4))
        x_wires = (0, 1, 2, 3, 3, 2, 1, 0)
        case = Benchmark("cascading-cancellations", 5, (cx, cx, *(Gate("x", (), (i,)) for i in x_wires)), ())
        client = LLVQMClient()
        env = _environment([case], client)
        operator_ids = [env.gate_names.index(name) + 1 for name in ("x", "cx", "ccx")]
        observation, info = env.reset()
        pairs, _ = _signals(observation, operator_ids)
        self.assertEqual(pairs.tolist(), [1, 1, 0])
        action = _greedy(client, pairs, info)
        self.assertEqual(action, 1)
        _, _, _, _, result = env.step(action)
        self.assertEqual(result["cost"], 8)
        self.assertEqual(env.weights.score(client.optimize(case.llq, ("cancel-cx",)).metrics), 10)


if __name__ == "__main__":
    unittest.main()
