"""Offline regression for the Python corpus driver and its Lean backend."""

import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[2]
ORIGINAL = b"""llq 1
theory Demo
use phase
use cyclotomic
angle theta
qubit q
qubit r
gate x q
gate rz theta q
gate rz pi/4 q
gate rz -1/3 q
gate rz 1/7 r
gate cx r q
gate p pi/8 q
gate p 1/10 q
measure r
measure q
"""
OPTIMIZED = b"""llq 1
theory Demo
use phase
use cyclotomic
angle theta
qubit q
qubit r
gate x q
gate rz theta+pi/4+-1/3 q
gate rz 1/7 r
gate cx r q
gate p pi/8 q
gate p 1/10 q
measure r
measure q
"""
UNCHANGED = b"""llq 1
qubit q0
qubit q1
gate rz 1/8 q0
gate rz 1/4 q1
gate cx q0 q1
measure q0
"""


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def run(*args, env=None):
    return subprocess.run(args, cwd=ROOT, env=env, capture_output=True, text=True, timeout=180)


class RewriteBatches(unittest.TestCase):
    @staticmethod
    def runner():
        spec = importlib.util.spec_from_file_location("run_rewrite_loop", ROOT / "corpus/run_rewrite_loop.py")
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        return runner

    @staticmethod
    def jobs(directory, count):
        directory.mkdir()
        return [{"input": f"circuit-{index}", "output": str(directory / f"{index}.llq"),
                 "trace": str(directory / f"{index}.trace.json")} for index in range(count)]

    @staticmethod
    def checkpoint(job, mode):
        index = int(job["input"].removeprefix("circuit-"))
        record = {"steps": index, "elapsed_ns": index, "output": f"{index}\n",
                  "trace": f"trace {index}\n" if mode == "rewrite" else None}
        Path(job["checkpoint"]).write_text(json.dumps(record), encoding="utf-8")

    def test_splits_a_timed_out_batch_and_keeps_result_order(self):
        runner = self.runner()
        calls = []

        def lean(arguments):
            batch = json.loads(Path(arguments[-1]).read_text())
            calls.append([job["input"] for job in batch])
            if len(batch) > 4:
                for job in batch[:2]:
                    self.checkpoint(job, "rewrite")
                raise subprocess.TimeoutExpired(arguments, 180)
            for job in batch:
                self.checkpoint(job, "rewrite")

        with tempfile.TemporaryDirectory() as directory, patch.object(runner, "checked_run", lean):
            root = Path(directory)
            jobs = self.jobs(root / "first", 11)
            result = runner.run_batch("rewrite", "rule.json", root / "jobs.json", jobs, root)
            self.assertEqual([row["steps"] for row in result], list(range(11)))
        self.assertEqual(calls, [[f"circuit-{i}" for i in part] for part in
                                 (range(8), range(2, 5), range(5, 8), range(8, 11))])

    def test_resume_keeps_completed_jobs_and_binds_replay_to_the_trace(self):
        runner = self.runner()
        for mode in ("rewrite", "replay"):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                calls = []

                def lean(arguments):
                    batch = json.loads(Path(arguments[-1]).read_text())
                    calls.append([job["input"] for job in batch])
                    for job in batch:
                        if len(calls) == 1 and job["input"] == "circuit-2":
                            raise KeyboardInterrupt
                        self.checkpoint(job, mode)

                with patch.object(runner, "checked_run", lean):
                    first = self.jobs(root / "first", 3)
                    retry = self.jobs(root / "retry", 3)
                    for job in first + retry:
                        Path(job["trace"]).write_text(job["input"], encoding="utf-8")
                    with self.assertRaises(KeyboardInterrupt):
                        runner.run_batch(mode, "rule.json", root / "jobs.json", first, root)
                    if mode == "replay":
                        Path(retry[1]["trace"]).write_text("changed trace", encoding="utf-8")
                    result = runner.run_batch(mode, "rule.json", root / "jobs.json", retry, root)
                    self.assertEqual([row["steps"] for row in result], [0, 1, 2])
                    expected = ["circuit-2"] if mode == "rewrite" else ["circuit-1", "circuit-2"]
                    self.assertEqual(calls, [["circuit-0", "circuit-1", "circuit-2"], expected])
                    for i, job in enumerate(retry):
                        self.assertEqual(Path(job["output"]).read_text(), f"{i}\n")

    def test_rejects_groups_crossing_the_holdout_boundary(self):
        runner = self.runner()
        base = {"instance": "one", "status": "verified", "route": "prepared_qasm",
                "source": "mqt-bench", "family": "one-family", "split": "train"}
        heldout = {**base, "instance": "two", "split": "evaluation"}
        data = "\n".join(json.dumps(row) for row in (base, heldout)).encode()
        with self.assertRaisesRegex(ValueError, "family .* crosses"):
            runner.load_instances(data)

    def test_selects_only_verified_static_rewrite_inputs(self):
        runner = self.runner()
        static = {"instance": "static", "status": "verified", "route": "prepared_qasm", "source": "mqt-bench"}
        dynamic = {**static, "instance": "feedback", "analysis_status": "unsupported_dynamic"}
        for dynamic_route in ("prepared_qasm", "prepared_qir"):
            row = {**dynamic, "route": dynamic_route}
            data = "\n".join(json.dumps(case) for case in (static, row)).encode()
            self.assertEqual(runner.load_instances(data), [static])
        with self.assertRaisesRegex(ValueError, "No verified static LLQ"):
            runner.load_instances(json.dumps(dynamic).encode())


class PilotReadout(unittest.TestCase):
    def test_audits_public_order_copies_and_private_measurements(self):
        spec = importlib.util.spec_from_file_location("run_pilot", ROOT / "corpus/run_pilot.py")
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        cli = ROOT / "ci/.lake/build/bin/llvqm"
        sources = {"local": {"revision": "test", "license_spdx": "MIT", "license_file": ""}}
        with tempfile.TemporaryDirectory() as directory:
            pilot = runner.Pilot(str(cli), None, Path(directory), sources)
            for body, expected in [
                ("output bit[2] out; out[1] = measure q[0]; out[0] = measure q[1];", [1, 0]),
                ("output bit a; output bit b; bit t; t = measure q[0]; measure q[1]; a = t; b = t;", [0, 0]),
                ("measure q[0]; measure q[1];", []),
            ]:
                with self.subTest(expected=expected):
                    source = f"OPENQASM 3.0; qubit[2] q; {body}".encode()
                    row = pilot.attempt("local/test", "regression", "local", "", "qasm", "test", source)
                    self.assertEqual(row["status"], "verified", row)
                    self.assertEqual(row["metrics"]["measurements"], 2)
                    self.assertEqual(row["metrics"]["ordered_readout_sha256"], sha256(json.dumps(expected).encode()))

    def test_records_dynamic_import_separately_from_static_analysis(self):
        spec = importlib.util.spec_from_file_location("run_pilot", ROOT / "corpus/run_pilot.py")
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        cli = ROOT / "ci/.lake/build/bin/llvqm"
        sources = {"local": {"revision": "test", "license_spdx": "MIT", "license_file": ""}}
        source = (ROOT / "examples/feedback.qasm").read_bytes()
        with tempfile.TemporaryDirectory() as directory:
            pilot = runner.Pilot(str(cli), None, Path(directory), sources)
            row = pilot.attempt("local/feedback", "regression", "local", "", "qasm", "test", source)
            self.assertEqual(row["status"], "verified", row)
            self.assertEqual(row["analysis_status"], "unsupported_dynamic")
            self.assertTrue((pilot.llq / row["llq_sha256"]).read_bytes().startswith(b"llq 3\n"))
            self.assertNotIn("metrics", row)
            summary = runner.summarize([row])
            self.assertEqual(summary["instances_verified"], 1)
            self.assertEqual(summary["routes"]["test"]["analysis_unsupported_dynamic"], 1)


class RewriteLoop(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls.report, cls.rule, cls.cache = cls.run_fixture(cls.directory / "first", "11")

    @staticmethod
    def run_fixture(directory, seed):
        cache = directory / "cache"
        llq_store = cache / "llq/sha256"
        llq_store.mkdir(parents=True, exist_ok=True)
        fixtures = [
            ("mqt-bench/custom", "prepared_qasm", "MIT", "openqasm3-affine-rational-pi", ORIGINAL),
            ("mqt-bench/custom", "prepared_qir", "MIT", "binary64-exact-dyadic",
             ORIGINAL.replace(b"pi/4", b"884279719003555/1125899906842624")),
            ("qiskit-benchpress/custom", "qasm2_via_qpy", "Apache-2.0", "binary64-exact-dyadic", UNCHANGED),
        ]
        rows = []
        for instance, route, license_spdx, angle_model, data in fixtures:
            key = sha256(data)
            (llq_store / key).write_bytes(data)
            rows.append({"instance": instance, "family": "regression", "source": instance.split("/")[0],
                         "license_spdx": license_spdx, "angle_model": angle_model, "status": "verified",
                         "route": route, "split": "development", "llq_sha256": key})
        # The held-out payload need not be present in the development cache.
        rows.append({"instance": "mqt-bench/heldout", "family": "heldout", "source": "mqt-bench",
                     "status": "verified", "route": "prepared_qasm", "split": "evaluation",
                     "llq_sha256": sha256(b"llq 1\nqubit q\ngate rz pi/9 q\ngate rz pi/11 q\n")})
        manifest = directory / "attempts.jsonl"
        manifest.write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")
        output = directory / "output"
        env = {**os.environ, "PYTHONHASHSEED": seed, "PYTHONNOUSERSITE": "1"}
        env.pop("PYTHONPATH", None)
        env.pop("PYTHONHOME", None)
        process = run(sys.executable, str(ROOT / "corpus/run_rewrite_loop.py"), "--manifest", str(manifest),
                      "--cache", str(cache), "--output", str(output), env=env)
        if process.returncode:
            raise RuntimeError(process.stdout + process.stderr)
        return (json.loads((output / "results.json").read_text(encoding="utf-8")),
                (output / "merge-rz.json").read_bytes(), cache)

    def test_pipeline_replays_exact_outputs_and_feedback(self):
        report = self.report
        self.assertEqual(report["instances"], 2)
        self.assertEqual(report["replay_verified"], 2)
        self.assertEqual(report["improved_instances"], 1)
        self.assertEqual(report["applications"], 2)
        self.assertEqual(report["cost_reduction"], 4)
        self.assertEqual(report["rule_sha256"], sha256(self.rule))
        self.assertEqual(json.loads(self.rule)["rhs"][0]["angles"], ["a+b"])

        exact, control = report["circuits"]
        self.assertEqual(exact["input_llq_sha256"], sha256(ORIGINAL))
        self.assertEqual(exact["output_llq_sha256"], sha256(OPTIMIZED))
        self.assertEqual((self.cache / "llq/sha256" / sha256(OPTIMIZED)).read_bytes(), OPTIMIZED)
        self.assertEqual(control["output_llq_sha256"], sha256(UNCHANGED))
        self.assertEqual(control["applications"], 0)

        trace = self.trace_bytes()
        self.assertEqual(sha256(trace), exact["trace_sha256"])
        decoded = json.loads(trace)
        self.assertEqual(decoded["schema_version"], 2)
        self.assertEqual(decoded["steps"], [
            {"position": 1, "wire": 0, "first": "theta", "second": "pi/4"},
            {"position": 1, "wire": 0, "first": None, "second": "-1/3"},
        ])
        self.assertEqual([(item["rule"]["name"], item["occurrences"])
                          for item in report["feedback"]["candidates"]], [("merge-p", 1)])
        self.assertEqual(report["feedback"]["new_adjacent_windows"], [{
            "window": [["x", [0]], ["rz", [0]], ["rz", [1]]], "additional_occurrences": 1,
        }])

    def test_artifacts_are_stable_across_python_hash_seeds(self):
        report, rule, _ = self.run_fixture(self.directory / "second", "43")
        self.assertEqual(rule, self.rule)

        def omit_timings(data):
            return {**data, "circuits": [
                {key: value for key, value in row.items() if key not in ("rewrite_ns", "replay_ns")}
                for row in data["circuits"]
            ]}

        self.assertEqual(omit_timings(report), omit_timings(self.report))

    def test_real_checkpoints_keep_results_and_timings_on_resume(self):
        paths = sorted((self.cache / "rewrite-checkpoints").glob("*/*.json"))
        self.assertEqual(len(paths), 4)
        modified = [path.stat().st_mtime_ns for path in paths]
        report, rule, _ = self.run_fixture(self.directory / "first", "11")
        self.assertEqual(report, self.report)
        self.assertEqual(rule, self.rule)
        self.assertEqual([path.stat().st_mtime_ns for path in paths], modified)

    def trace_bytes(self):
        return (self.cache / "rewrite-traces/sha256" / self.report["circuits"][0]["trace_sha256"]).read_bytes()

    def replay_with_lean(self, rule, trace):
        with tempfile.TemporaryDirectory(dir=self.directory) as temp:
            directory = Path(temp)
            rule_path = directory / "rule.json"
            trace_path = directory / "trace.json"
            jobs_path = directory / "jobs.json"
            output = directory / "output.llq"
            rule_path.write_bytes(rule)
            trace_path.write_bytes(trace)
            jobs_path.write_text(json.dumps([{
                "input": str(self.cache / "llq/sha256" / sha256(ORIGINAL)),
                "output": str(output), "trace": str(trace_path),
            }]), encoding="utf-8")
            process = run("lake", "env", "lean", "-DwarningAsError=true", "--run", "corpus/Rewrite.lean",
                          "replay", str(rule_path), str(jobs_path))
            return process, output.read_bytes() if output.exists() else None

    def reject_with_lean(self, rule, trace, message):
        process, output = self.replay_with_lean(rule, trace)
        self.assertNotEqual(process.returncode, 0)
        self.assertIn(message, process.stdout + process.stderr)
        self.assertIsNone(output)

    def test_rejects_a_changed_exact_binding(self):
        trace = json.loads(self.trace_bytes())
        trace["steps"][0]["first"] = "theta+1/1000"
        self.reject_with_lean(self.rule, json.dumps(trace).encode(), "rewrite bindings differ")

    def test_replays_legacy_trace(self):
        trace = json.loads(self.trace_bytes())
        trace["schema_version"] = 1
        trace["steps"][1]["first"] = "theta+pi/4"
        process, output = self.replay_with_lean(self.rule, json.dumps(trace).encode())
        self.assertEqual(process.returncode, 0, process.stdout + process.stderr)
        self.assertEqual(output, OPTIMIZED)

    def test_rejects_a_valid_rule_without_a_matching_certificate(self):
        candidate = json.loads(self.rule)
        candidate["rhs"][0]["angles"] = ["a+-b"]
        self.reject_with_lean(json.dumps(candidate).encode(), self.trace_bytes(), "rule has no certificate")


if __name__ == "__main__":
    unittest.main()
