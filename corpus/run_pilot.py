"""Import the pinned corpus samples and audit their angle representations."""

import argparse
import hashlib
import json
import os
import platform
import re
import struct
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal
from fractions import Fraction
from importlib.metadata import distribution, version
from io import BytesIO, StringIO
from pathlib import Path
from tempfile import NamedTemporaryFile

HERE = Path(__file__).resolve().parent
SEED = 1729
BASIS = "x h z s sdg t tdg sx rx ry rz p cx cz swap ccx cp crz".split()
MIT_MARK = "SPDX-License-Identifier: MIT"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked_command(args, data=None):
    return subprocess.run(args, input=data, capture_output=True, check=True, timeout=120,
                          env={**os.environ, "LLVQM_PYTHON": sys.executable}).stdout


def store(directory, data):
    key = digest(data)
    path = directory / key
    if not path.exists() or path.read_bytes() != data:
        with NamedTemporaryFile(dir=directory, delete=False) as stream:
            stream.write(data)
        Path(stream.name).replace(path)
    return key


def qpy_dump(circuit):
    from qiskit import qpy

    stream = BytesIO()
    qpy.dump(circuit, stream)
    return stream.getvalue()


def mqt_export(circuit, fmt, level):
    from mqt.bench.output import OutputFormat, write_circuit
    from qiskit import qpy

    stream = BytesIO() if fmt == OutputFormat.QPY else StringIO()
    write_circuit(circuit, stream, level, fmt)
    result = stream.getvalue()
    if fmt == OutputFormat.QPY:
        saved, = qpy.load(BytesIO(result))
        header = saved.metadata["mqt_bench"]
    else:
        header = result
        result = result.encode()
    if MIT_MARK not in header:
        raise ValueError("Missing MQT Bench artifact license identifier")
    return result


def add_phase(qasm, phase):
    if not phase:
        return qasm
    anchor = b'include "stdgates.inc";\n'
    if anchor not in qasm or re.search(rb"^\s*gphase\s*\(", qasm, flags=re.M):
        raise ValueError("Unexpected QASM export while restoring the circuit global phase")
    # Decimal.from_float writes the exact dyadic value of the Qiskit phase.
    return qasm.replace(anchor, anchor + f"gphase({Decimal.from_float(phase):f});\n".encode(), 1)


def circuit_details(circuit):
    qubits = len(circuit["qubits"])
    gates = Counter()
    angle_tokens = []
    phases = []
    parents = list(range(qubits))
    depths = [0] * qubits
    active = set()

    def root(q):
        while parents[q] != q:
            parents[q] = parents[parents[q]]
            q = parents[q]
        return q

    for gate in circuit["gates"]:
        name, angles, indices = gate["name"], gate["angles"], gate["wires"]
        gates[name] += 1
        angle_tokens.extend(angles)
        if name == "gphase":
            phases.extend(angles)
        if indices:
            active.update(indices)
            level = 1 + max(depths[q] for q in indices)
            for q in indices:
                depths[q] = level
                parents[root(q)] = root(indices[0])
    components = Counter(root(q) for q in active)
    return {"qubits": qubits, "gates": gates.total(), "logical_depth": max(depths, default=0),
            "largest_active_component": max(components.values(), default=0),
            "gate_counts": dict(sorted(gates.items())), "measurements": circuit["measurements"],
            "ordered_readout_sha256": digest(json.dumps(circuit["outputs"]).encode())}, angle_tokens, phases


def binary64_args(data, fmt):
    if fmt == "qiskit":
        from qiskit import qpy

        circuit, = qpy.load(BytesIO(data))
        if circuit.global_phase:
            yield Fraction.from_float(float(circuit.global_phase))
        for inst in circuit.data:
            for value in inst.operation.params:
                yield Fraction.from_float(float(value))
    else:
        for line in data.splitlines():
            if b"call void @__quantum__qis__" not in line:
                continue
            for token in re.findall(rb"\bdouble\s+([^\s,)]+)", line):
                if token.startswith((b"0x", b"f0x")):
                    bits = int(token.removeprefix(b"f").removeprefix(b"0x"), 16)
                    value, = struct.unpack(">d", bits.to_bytes(8, "big"))
                else:
                    value = float(token)
                yield Fraction.from_float(value)


def error_kind(message):
    for pattern, label in [("unsupported OpenQASM version", "qasm_version"), ("barrier", "barrier"),
                           ("limit exceeded", "expansion_limit"), ("unsupported", "unsupported")]:
        if pattern in message:
            return label
    return "import_error"


class Pilot:
    def __init__(self, cli, llvm_as, cache, sources):
        self.cli = cli
        self.llvm_as = llvm_as
        self.sources = sources
        self.raw = cache / "raw/sha256"
        self.llq = cache / "llq/sha256"
        for directory in (self.raw, self.llq):
            directory.mkdir(parents=True, exist_ok=True)

    def attempt(self, instance, family, provider, path, fmt, route, payload,
                parent=None, steps=(), phase=None):
        source = self.sources[provider]
        row = {
            "instance": instance, "family": family, "source": provider, "source_path": path,
            "revision": source["revision"], "license_spdx": source["license_spdx"],
            "license_file": source["license_file"], "source_sha256": store(self.raw, payload),
            "parent_sha256": parent, "format": fmt, "route": route, "transformations": steps,
        }
        options = ["--exact-qasm"] if fmt == "qasm" else []
        try:
            if fmt == "qir":
                checked_command([self.llvm_as, "-o", os.devnull, "-"], payload)
            llq = checked_command([self.cli, "to-ir", "--from", fmt, *options, "-"], payload)
            checked_command([self.cli, "verify", "-"], llq)
            if llq.startswith(b"llq 3\n"):
                return {**row, "status": "verified", "llq_sha256": store(self.llq, llq),
                        "analysis_status": "unsupported_dynamic"}
            circuit = json.loads(checked_command([self.cli, "opt", "--json", "-"], llq))
        except subprocess.CalledProcessError as exc:
            diagnostic = exc.stderr.decode(errors="replace").strip()
            return {**row, "status": "rejected", "reason": error_kind(diagnostic), "diagnostic": diagnostic}
        except subprocess.TimeoutExpired:
            return {**row, "status": "rejected", "reason": "timeout"}

        metrics, angles, phases = circuit_details(circuit)
        if fmt == "qasm":
            if phase is not None and [Fraction(x) for x in phases] != ([phase] if phase else []):
                raise ValueError(f"Global phase audit failed for {instance}")
            angle_model = "openqasm3-affine-rational-pi"
        else:
            if [Fraction(angle) for angle in angles] != list(binary64_args(payload, fmt)):
                raise ValueError(f"Binary64 angle audit failed for {instance} {fmt} {route}")
            angle_model = "binary64-exact-dyadic"
        lines = checked_command([self.cli, "inspect-ir", "-"], llq).decode().splitlines()
        return {**row, "status": "verified", "llq_sha256": store(self.llq, llq), "metrics": metrics,
                "coefficient_theory": {"presentation": lines[0].split("theory ", 1)[1],
                                       "required_features": lines[1].split(": ", 1)[1],
                                       "assumed_features": lines[2].split(": ", 1)[1],
                                       "model": lines[3]},
                "angle_model": angle_model, "angles": len(angles), "global_phases": phases,
                "formal_pi_angles": sum("pi" in angle for angle in angles)}

    def from_mqt(self, family, width):
        from mqt.bench import BenchmarkLevel, get_benchmark
        from mqt.bench.output import OutputFormat
        from qiskit import transpile
        from qiskit.transpiler.passes import RemoveBarriers

        instance = f"mqt-bench/{family}-{width}"
        original = get_benchmark(family, BenchmarkLevel.ALG, width, seed=SEED)
        raw = mqt_export(original, OutputFormat.QPY, BenchmarkLevel.ALG)
        original_row = self.attempt(instance, family, "mqt-bench", instance, "qiskit", "published_qpy", raw)
        steps = ["qiskit.transpile(optimization_level=0, fixed basis)", "qiskit.RemoveBarriers"]
        prepared = RemoveBarriers()(transpile(original, basis_gates=BASIS, optimization_level=0,
                                               seed_transpiler=SEED, num_processes=1))
        rows = [original_row]
        for fmt, export_type in [("qiskit", OutputFormat.QPY), ("qasm", OutputFormat.QASM3),
                                 ("qir", OutputFormat.QIR)]:
            payload = mqt_export(prepared, export_type, BenchmarkLevel.INDEP)
            provenance = [*steps, export_type.value]
            parent = original_row["source_sha256"]
            phase = None
            if fmt == "qasm":
                value = float(prepared.global_phase)
                phase = Fraction.from_float(value)
                if value:
                    exporter_digest = store(self.raw, payload)
                    payload = add_phase(payload, value)
                    provenance.append({"restored_exact_global_phase": str(phase),
                                       "unpatched_export_sha256": exporter_digest})
            rows.append(self.attempt(instance, family, "mqt-bench", instance, fmt, f"prepared_{fmt}",
                                     payload, parent, provenance, phase))
        return rows

    def from_benchpress(self, checkout, path):
        from qiskit import qasm2

        instance = "qiskit-benchpress/" + Path(path).stem
        family = Path(path).parent.name
        revision = self.sources["qiskit-benchpress"]["revision"]
        payload = checked_command(["git", "-C", str(checkout), "show", f"{revision}:{path}"])
        raw = self.attempt(instance, family, "qiskit-benchpress", path, "qasm", "published_qasm2", payload)
        circuit = qasm2.loads(payload.decode(), include_path=(), strict=True)
        derived = self.attempt(instance, family, "qiskit-benchpress", path, "qiskit", "qasm2_via_qpy",
                               qpy_dump(circuit), raw["source_sha256"],
                               ["qiskit.qasm2 strict built-in qelib1 convention", "qiskit.qpy.dump"])
        return [raw, derived]


def summarize(rows):
    routes = defaultdict(Counter)
    success = defaultdict(set)
    attempts = set()
    unique_llq = set()
    domains = Counter()
    pi_hashes = set()
    large_hashes = set()
    largest = 0
    for row in rows:
        instance = row["instance"]
        attempts.add(instance)
        route = routes[row["route"]]
        route["attempted"] += 1
        if row["status"] == "verified":
            route["verified"] += 1
            success[instance].add(row["llq_sha256"])
            unique_llq.add(row["llq_sha256"])
            if row.get("analysis_status") == "unsupported_dynamic":
                route["analysis_unsupported_dynamic"] += 1
                continue
            metrics = row["metrics"]
            largest = max(largest, metrics["gates"])
            if metrics["gates"] >= 1000 and metrics["largest_active_component"] >= 40:
                large_hashes.add(row["llq_sha256"])
            domains[row["angle_model"]] += row["angles"]
            domains["formal_pi"] += row["formal_pi_angles"]
            if row["formal_pi_angles"]:
                pi_hashes.add(row["llq_sha256"])
        else:
            route[row["reason"]] += 1
    groups = []
    for digests in success.values():
        distinct = []
        for group in groups:
            if digests.isdisjoint(group):
                distinct.append(group)
            else:
                digests = digests | group
        groups = [*distinct, digests]
    models = ("binary64-exact-dyadic", "openqasm3-affine-rational-pi")
    return {
        "instances_attempted": len(attempts), "instances_verified": len(groups),
        "unique_verified_llq_encodings": len(unique_llq), "largest_verified_gate_count": largest,
        "instances_with_connected_width_40_and_1000_gates": sum(
            not group.isdisjoint(large_hashes) for group in groups),
        "routes": {route: {**result, "verified": result["verified"]} for route, result in routes.items()},
        "coefficient_audit": {
            "angles_by_model": {model: domains[model] for model in models},
            "formal_pi_angles": domains["formal_pi"],
            "instances_with_formal_pi": sum(not group.isdisjoint(pi_hashes) for group in groups),
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchpress", type=Path, required=True)
    parser.add_argument("--cli", default=str(HERE.parent / "ci/.lake/build/bin/llvqm"))
    parser.add_argument("--llvm-as", default="llvm-as")
    parser.add_argument("--cache", type=Path, default=HERE / ".cache")
    parser.add_argument("--output", type=Path, default=HERE / "manifests/pilot-v1")
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    sources = json.loads((HERE / "sources.lock.json").read_text())
    for source in sources.values():
        if digest((HERE / source["license_file"]).read_bytes()) != source["license_sha256"]:
            raise ValueError("Checked-in source license does not match the lock")
    mqt = sources["mqt-bench"]
    benchpress = sources["qiskit-benchpress"]
    mqt_distribution = distribution("mqt-bench")
    license_path, = [path for path in mqt_distribution.files if path.name == "LICENSE"]
    benchpress_license = checked_command(["git", "-C", str(args.benchpress), "show",
                                         f"{benchpress['revision']}:LICENSE.txt"])
    if (version("mqt-bench") != mqt["revision"] or
            digest(mqt_distribution.locate_file(license_path).read_bytes()) != mqt["license_sha256"] or
            digest(benchpress_license) != benchpress["license_sha256"]):
        raise ValueError("Source identity or license differs from the lock")

    pilot = Pilot(args.cli, args.llvm_as, args.cache, sources)
    benchpress_cases = [f"benchpress/qasm/qv/qv_N{width:03}_12345.qasm"
                        for width in range(benchpress["quantum_volume_widths"][0],
                                           benchpress["quantum_volume_widths"][1] + 1)]
    benchpress_cases.extend(benchpress["other_paths"])
    rows = []
    with ThreadPoolExecutor(max_workers=args.workers) as executor:
        jobs = [executor.submit(pilot.from_mqt, family, width)
                for family, (first, last) in mqt["widths"].items() for width in range(first, last + 1)]
        jobs.extend(executor.submit(pilot.from_benchpress, args.benchpress, path)
                    for path in benchpress_cases)
        for job in jobs:
            group = job.result()
            rows.extend(group)
            print(group[0]["instance"], [row["status"] for row in group], file=sys.stderr, flush=True)
    summary = summarize(rows)
    summary["configuration"] = {"seed": SEED, "basis": BASIS, "mqt_core": version("mqt-core"),
                                "qiskit": version("qiskit"), "python": platform.python_version(),
                                "llvm_as": checked_command([args.llvm_as, "--version"]).decode().splitlines()[0],
                                "llvqm": checked_command([args.cli, "--version"]).decode().strip(),
                                "llvqm_sha256": digest(Path(args.cli).read_bytes())}
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "attempts.jsonl").write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")
    (args.output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
