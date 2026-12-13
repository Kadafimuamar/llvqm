"""Mine a rule, check its Lean certificate, and replay it on the import pilot."""

import argparse
import hashlib
import json
import os
import signal
import subprocess
from collections import Counter
from pathlib import Path
from tempfile import NamedTemporaryFile, TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ROUTES = {"mqt-bench": "prepared_qasm", "qiskit-benchpress": "qasm2_via_qpy"}
DEVELOPMENT_SPLITS = {"train", "training", "dev", "development"}
ROTATION_FEATURES = {
    "p": ["phase"], "rz": ["phase"], "rx": ["hadamard", "phase"],
    "ry": ["half", "cyclotomic", "phase"],
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def atomic_write(path, data):
    with NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(data)
            stream.close()
            temporary.replace(path)
        finally:
            temporary.unlink(missing_ok=True)


def write_json(path, data):
    atomic_write(path, (json.dumps(data, indent=2) + "\n").encode())


def store(directory, data):
    key = digest(data)
    path = directory / key
    if not path.exists() or path.read_bytes() != data:
        atomic_write(path, data)
    return key


def load_instances(manifest_data):
    rows = [json.loads(line) for line in manifest_data.decode().splitlines()]
    verified = [row for row in rows if row["status"] == "verified"]
    if any("split" in row for row in rows):
        development = []
        groups = {}
        for row in verified:
            split = row.get("split")
            if not isinstance(split, str) or not split:
                raise ValueError(f"Missing split for verified instance {row['instance']}")
            eligible = split in DEVELOPMENT_SPLITS
            for field in ("instance", "family", "lineage_id", "llq_sha256"):
                if (value := row.get(field)) is not None:
                    if groups.setdefault((field, value), eligible) != eligible:
                        raise ValueError(f"{field} {value!r} crosses the development and held-out splits")
            if eligible:
                development.append(row)
        verified = development
    preferred = [row for row in verified if row["route"] == ROUTES.get(row["source"])]
    instances = {row["instance"] for row in verified if row.get("analysis_status") != "unsupported_dynamic"}
    configured = {row["instance"] for row in preferred}
    if len(preferred) != len(configured) or not instances.issubset(configured):
        raise ValueError("Expected exactly one configured LLQ representation for every verified development instance")
    selected = [row for row in preferred if row.get("analysis_status") != "unsupported_dynamic"]
    if not selected:
        raise ValueError("No verified static LLQ is available for the rewrite pilot")
    return sorted(selected, key=lambda row: row["instance"])


def gate_shapes(payload):
    """Read gate names and ordered wire roles from checked, canonical LLQ."""
    wires = set()
    shapes = []
    for line in payload.decode().splitlines():
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "qubit":
            wires.add(fields[1])
        elif fields[0] == "gate":
            shapes.append((fields[1], tuple(operand for operand in fields[2:] if operand in wires)))
    return shapes


def same_wire_pairs(shapes):
    return Counter(left[0] for left, right in zip(shapes, shapes[1:])
                   if left == right and left[0] in ROTATION_FEATURES)


def windows(shapes):
    counts = Counter()
    for first, second, third in zip(shapes, shapes[1:], shapes[2:]):
        roles = {}
        pattern = tuple((gate, tuple(roles.setdefault(wire, len(roles)) for wire in operands))
                        for gate, operands in (first, second, third))
        counts[pattern] += 1
    return counts


def metrics(shapes):
    depth = {}
    for _, wires in shapes:
        if wires:
            level = 1 + max(depth.get(wire, 0) for wire in wires)
            depth.update((wire, level) for wire in wires)
    two_qubit = sum(len(wires) == 2 for _, wires in shapes)
    logical = max(depth.values(), default=0)
    return {"gates": len(shapes), "two_qubit_gates": two_qubit, "depth": logical,
            "cost": len(shapes) + 2 * two_qubit + logical}


def candidate(gate):
    def call(angle):
        return {"gate": gate, "angles": [angle], "wires": ["q"]}

    return {"schema_version": 1, "name": f"merge-{gate}", "wires": ["q"], "angles": ["a", "b"],
            "requires": ROTATION_FEATURES[gate], "angle_equalities": [],
            "lhs": [call("a"), call("b")], "rhs": [call("a+b")]}


def checked_run(arguments, timeout=180):
    posix = os.name == "posix"
    with subprocess.Popen(arguments, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True, start_new_session=posix) as process:
        try:
            stdout, stderr = process.communicate(timeout=timeout)
        except (subprocess.TimeoutExpired, KeyboardInterrupt):
            # Lake launches Lean as a child. Stop both before retrying a batch.
            if posix:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            else:
                process.kill()
            process.wait()
            raise
        if process.returncode:
            raise RuntimeError(f"{' '.join(map(str, arguments))}\n{stdout}{stderr}")
    return stdout


def run_batch(mode, rule_file, jobs_file, jobs, checkpoints):
    def work_remaining(batch):
        return [(i, job) for i, job in batch if not Path(job["checkpoint"]).is_file()]

    def run_chunk(batch):
        batch = work_remaining(batch)
        if not batch:
            return
        write_json(jobs_file, [job for _, job in batch])
        try:
            checked_run(["lake", "env", "lean", "-DwarningAsError=true", "--run", "corpus/Rewrite.lean",
                         mode, str(rule_file), str(jobs_file)])
        except subprocess.TimeoutExpired as error:
            pending = work_remaining(batch)
            if not pending:
                return
            if len(batch) == 1:
                index, job = pending[0]
                raise RuntimeError(f"Lean {mode} timed out for circuit {index + 1} ({job['input']})") from error
            middle = (len(pending) + 1) // 2
            run_chunk(pending[:middle])
            run_chunk(pending[middle:])
        if work_remaining(batch):
            raise ValueError(f"Lean returned an incomplete {mode} batch")

    cached_jobs = []
    for index, job in enumerate(jobs):
        trace_hash = f"-{digest(Path(job['trace']).read_bytes())}" if mode == "replay" else ""
        path = checkpoints / f"{mode}-{index}{trace_hash}.json"
        cached_jobs.append((index, dict(job, checkpoint=str(path))))
    # Amortize interpreter startup and bound the deadline independently of corpus size.
    batch_size = 8
    for start in range(0, len(cached_jobs), batch_size):
        run_chunk(cached_jobs[start:start + batch_size])

    rows = []
    for _, job in cached_jobs:
        record = json.loads(Path(job["checkpoint"]).read_bytes())
        Path(job["output"]).write_bytes(record["output"].encode())
        if mode == "rewrite":
            Path(job["trace"]).write_bytes(record["trace"].encode())
        rows.append({"steps": record["steps"], "elapsed_ns": record["elapsed_ns"]})
    return rows


def run_loop(manifest, cache, work):
    llq_store = cache / "llq/sha256"
    trace_store = cache / "rewrite-traces/sha256"
    trace_store.mkdir(parents=True, exist_ok=True)
    manifest_data = manifest.read_bytes()
    manifest_hash = digest(manifest_data)
    instances = load_instances(manifest_data)
    jobs = []
    observations = Counter()
    for index, row in enumerate(instances):
        original = llq_store / row["llq_sha256"]
        payload = original.read_bytes()
        if digest(payload) != row["llq_sha256"]:
            raise ValueError(f"Input hash mismatch for {row['instance']}")
        observations.update(same_wire_pairs(gate_shapes(payload)))
        jobs.append({"input": str(original), "output": str(work / f"{index}.llq"),
                     "trace": str(work / f"{index}.trace.json")})

    if not observations["rz"]:
        raise ValueError("The development corpus contains no windows supported by the RZ proof template")
    rule = candidate("rz")
    rule_file = work / "candidate.json"
    write_json(rule_file, rule)
    rule_hash = digest(rule_file.read_bytes())
    engine_files = [ROOT / name for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml",
                                             "LLVQM.lean", "corpus/Rewrite.lean", "corpus/run_rewrite_loop.py")]
    engine_files.extend((ROOT / "LLVQM").rglob("*.lean"))
    metadata = {file.relative_to(ROOT).as_posix(): digest(file.read_bytes()) for file in engine_files}
    run_key = digest(json.dumps([manifest_hash, rule_hash, metadata], sort_keys=True).encode())
    checkpoints = cache / "rewrite-checkpoints" / run_key
    checkpoints.mkdir(parents=True, exist_ok=True)
    checked_run(["lake", "--wfail", "build", "LLVQM.IR.Verified"])
    rewrites = run_batch("rewrite", rule_file, work / "jobs.json", jobs, checkpoints)
    replay_jobs = [dict(job, output=str(work / f"{index}.replay.llq")) for index, job in enumerate(jobs)]
    replays = run_batch("replay", rule_file, work / "replay.json", replay_jobs, checkpoints)

    feedback = Counter()
    exposed = Counter()
    outcomes = []
    for row, job, replay, rewrite_measure, replay_measure in zip(
            instances, jobs, replay_jobs, rewrites, replays, strict=True):
        data = Path(job["output"]).read_bytes()
        steps = rewrite_measure["steps"]
        if data != Path(replay["output"]).read_bytes() or steps != replay_measure["steps"]:
            raise ValueError(f"Exact replay failed for {row['instance']}")
        original = gate_shapes(Path(job["input"]).read_bytes())
        optimized = gate_shapes(data)
        before = metrics(original)
        after = metrics(optimized)
        if steps != before["gates"] - after["gates"] or after["cost"] > before["cost"]:
            raise ValueError(f"Unexpected rewrite cost or gate count for {row['instance']}")
        feedback.update(same_wire_pairs(optimized))
        if steps:
            exposed.update(windows(optimized) - windows(original))
        outcomes.append({"instance": row["instance"], "family": row["family"], "source": row["source"],
                         "license_spdx": row["license_spdx"], "angle_model": row["angle_model"],
                         "input_llq_sha256": row["llq_sha256"], "output_llq_sha256": store(llq_store, data),
                         "trace_sha256": store(trace_store, Path(job["trace"]).read_bytes()),
                         "baseline": before, "optimized": after, "applications": steps,
                         "rewrite_ns": rewrite_measure["elapsed_ns"], "replay_ns": replay_measure["elapsed_ns"]})

    if not any(row["applications"] for row in outcomes):
        raise ValueError("The certified rule did not reduce any development circuit")
    return rule, {
        "schema_version": 1,
        "scope": "development",
        "input_manifest_sha256": manifest_hash,
        "rule_sha256": rule_hash,
        "certificate": "LLVQM.IR.Rule.certifiedMergeRz",
        "engine_theorem": "LLVQM.IR.Rule.rewriteRz_preservesCircuit",
        "implementation_sha256": dict(sorted(metadata.items())),
        "cost": "gates + 2 * two_qubit_gates + logical_depth",
        "instances": len(outcomes),
        "replay_verified": len(outcomes),
        "improved_instances": sum(row["applications"] != 0 for row in outcomes),
        "applications": sum(row["applications"] for row in outcomes),
        "cost_reduction": sum(row["baseline"]["cost"] - row["optimized"]["cost"] for row in outcomes),
        "mined_same_wire_pairs": dict(sorted(observations.items())),
        "feedback": {
            "remaining_same_wire_pairs": dict(sorted(feedback.items())),
            "candidates": [{"occurrences": count, "rule": candidate(gate)} for gate, count in feedback.most_common()],
            "new_adjacent_windows": [{"window": shape, "additional_occurrences": count}
                                     for shape, count in exposed.most_common(10)],
        },
        "circuits": outcomes,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, default=HERE / "manifests/pilot-v1/attempts.jsonl")
    parser.add_argument("--cache", type=Path, default=HERE / ".cache")
    parser.add_argument("--output", type=Path, default=HERE / "manifests/rewrite-v1")
    args = parser.parse_args()
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=cache) as work:
        rule, result = run_loop(args.manifest.resolve(), cache, Path(work))
    args.output.mkdir(parents=True, exist_ok=True)
    write_json(args.output / "merge-rz.json", rule)
    write_json(args.output / "results.json", result)
    print(f"Replayed {result['replay_verified']} circuits with {result['applications']} certified rewrites.")


if __name__ == "__main__":
    main()
