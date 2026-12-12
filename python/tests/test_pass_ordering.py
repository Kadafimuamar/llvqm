import json
import subprocess
import unittest
from unittest.mock import patch

import numpy as np
from gymnasium.error import ResetNeeded
from gymnasium.utils.env_checker import check_env

from llvqm_rl import CircuitMetrics, CostWeights, LLVQMClient, LLVQMError, PassOrderEnv


SOURCE = """llq 1
angle θ
qubit a
qubit b
qubit c
gate x a
gate x a
gate h b
gate cx b c
gate rz θ/2 a
gate gphase pi/7
measure c
measure a
"""
OPTIMIZED = SOURCE.replace("gate x a\ngate x a\n", "")
EMPTY = "llq 1\n"


class OptimizerInterface(unittest.TestCase):
    client = LLVQMClient()

    def test_schema_and_fixed_pipeline(self):
        self.assertIn("cancel-x", self.client.passes)
        result = subprocess.run(
            [self.client.executable, "opt", "--json", "--passes=cancel-x", "--verify-each", "-"],
            input=SOURCE, encoding="utf-8", capture_output=True, check=True,
        )
        data = json.loads(result.stdout)
        self.assertEqual(data["schema_version"], 1)
        self.assertEqual(data["llq"], OPTIMIZED)
        self.assertEqual(data["qubits"], ["a", "b", "c"])
        self.assertEqual(data["outputs"], [2, 0])
        self.assertEqual(data["gates"][2], {"name": "rz", "angles": ["θ/2"], "wires": [0]})

        original = self.client.optimize(SOURCE)
        self.assertEqual(original.metrics, CircuitMetrics(6, 1, 3))
        optimized = self.client.optimize(original.llq, ("cancel-x", "cancel-x"))
        self.assertEqual(optimized.llq, OPTIMIZED)
        self.assertEqual(optimized.metrics, CircuitMetrics(4, 1, 2))
        self.assertEqual(optimized.gates[-1].wires, ())

    def test_reports_invalid_input_and_pass(self):
        with self.assertRaisesRegex(LLVQMError, r"unknown wire"):
            self.client.optimize("llq 1\ngate x missing\n")
        with self.assertRaisesRegex(ValueError, r"Unknown LLQ pass"):
            self.client.optimize(SOURCE, ("unregistered",))


class EnvironmentContract(unittest.TestCase):
    client = LLVQMClient()

    def make_env(self, **kwargs):
        return PassOrderEnv((SOURCE, EMPTY), client=self.client, **kwargs)

    def test_gymnasium_contract(self):
        env = self.make_env()
        check_env(env, skip_render_check=True)

    def test_apply_stop_and_reward(self):
        env = self.make_env(max_steps=2)
        with self.assertRaises(ResetNeeded):
            env.step(1)
        observation, info = env.reset(seed=42, options={"circuit_index": 0})
        self.assertEqual(info["llq"], SOURCE)
        self.assertEqual(info["cost"], 11.0)
        np.testing.assert_array_equal(observation["metrics"], [3, 6, 1, 3, 2])
        self.assertEqual(env.gate_names[observation["gate_ids"][0] - 1], "x")
        np.testing.assert_array_equal(observation["wires"][3], [2, 3, 0])
        np.testing.assert_array_equal(observation["wires"][5:], 0)
        np.testing.assert_array_equal(observation["gate_ids"][6:], 0)
        with self.assertRaisesRegex(ValueError, "Invalid pass action"):
            env.step(2)

        observation, reward, terminated, truncated, info = env.step(1)
        self.assertFalse(terminated or truncated)
        self.assertTrue(env.observation_space.contains(observation))
        self.assertEqual(info, {"circuit_index": 0, "llq": OPTIMIZED, "cost": 8.0, "pass": "cancel-x"})
        self.assertAlmostEqual(reward, 2.9)
        np.testing.assert_array_equal(observation["metrics"], [3, 4, 1, 2, 1])
        _, reward, terminated, truncated, stopped = env.step(0)
        self.assertEqual((reward, terminated, truncated), (0.0, True, False))
        self.assertEqual(stopped["llq"], OPTIMIZED)
        with self.assertRaises(ResetNeeded):
            env.step(0)

    def test_seed_and_step_limit(self):
        env = self.make_env(max_steps=1)
        twin = self.make_env(max_steps=1)
        for seed in (6, 7, 12, 19):
            left, info = env.reset(seed=seed)
            right, twin_info = twin.reset(seed=seed)
            self.assertEqual(info, twin_info)
            for key in left:
                np.testing.assert_array_equal(left[key], right[key])
        env.reset(seed=6, options={"circuit_index": 1})
        observation, reward, terminated, truncated, info = env.step(1)
        self.assertEqual((reward, terminated, truncated), (-0.1, False, True))
        self.assertEqual(info["llq"], EMPTY)
        np.testing.assert_array_equal(observation["metrics"], [0, 0, 0, 0, 0])
        with self.assertRaises(ResetNeeded):
            env.step(0)

    def test_bounds_and_pass_registry(self):
        with self.assertRaisesRegex(ValueError, "observation capacity"):
            self.make_env(max_gates=5)
        with self.assertRaisesRegex(ValueError, "Lean standard registry"):
            self.make_env(passes=("unregistered",))
        with self.assertRaisesRegex(ValueError, "nonnegative"):
            CostWeights(depth=float("nan"))

    def test_failed_step_can_be_retried(self):
        env = self.make_env(max_steps=1)
        env.reset(seed=42, options={"circuit_index": 0})
        with patch.object(self.client, "optimize", side_effect=LLVQMError("CLI timed out")):
            with self.assertRaisesRegex(LLVQMError, "CLI timed out"):
                env.step(1)
        _, reward, terminated, truncated, info = env.step(1)
        self.assertEqual((terminated, truncated), (False, True))
        self.assertAlmostEqual(reward, 2.9)
        self.assertEqual(info["llq"], OPTIMIZED)


if __name__ == "__main__":
    unittest.main()
