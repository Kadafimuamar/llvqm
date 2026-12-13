"""Verify both sources, compile for a fixed IBM snapshot and run only local Aer jobs."""

import hashlib
import io
import json
from importlib.metadata import version
import os
from pathlib import Path
import subprocess
import sys

import numpy as np
from qiskit import QuantumCircuit, qasm3, qpy
from qiskit.quantum_info import Operator, Statevector
from qiskit.transpiler import generate_preset_pass_manager
from qiskit_aer import AerSimulator
from qiskit_ibm_runtime.fake_provider import FakeTorino

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CLI = Path(os.environ.get("LLVQM_CLI", ROOT / ".lake/build/bin/llvqm")).resolve()
SHOTS = 4096
TRANSPILE_SEED = 22
EXPECTED = {"00": 0.5, "01": 0.0, "10": 0.0, "11": 0.5}


def convert(*args, source):
    return subprocess.check_output([CLI, *args, "-"], input=source,
                                   env={**os.environ, "LLVQM_PYTHON": sys.executable})


def read_sources():
    files = (HERE / f"{basis}.qasm" for basis in ("zz", "xx"))
    return {path: path.read_bytes() for path in files}


def check_source_round_trips(inputs):
    for path, data in inputs.items():
        if data != path.read_bytes():
            raise RuntimeError(f"{path} changed during verification")
        ir = convert("to-ir", "--from", "qasm", "--binary64-qasm", source=data)
        qir = convert("to-qir", source=ir)
        if convert("to-qasm", "--from", "qir", "--binary64-qasm", source=qir) != data:
            raise ValueError(f"LLVQM text round trip failed for {path.name}")
    return {path.stem: data for path, data in inputs.items()}


def verified_sources():
    inputs = read_sources()
    # Re-elaborate include_str against the current files on every run.
    for args in (["build", "LLVQM.Quantum", "llvqm"],
                 ["env", "lean", "-DwarningAsError=true", str(HERE / "Verify.lean")]):
        subprocess.run(["lake", *args], cwd=ROOT, stdout=sys.stderr, check=True)
    return check_source_round_trips(inputs)


def calibration(target, edge):
    a, b = edge
    return {
        "readout_error": [target["measure"][i,].error for i in edge],
        "cz_error": target["cz"][a, b].error,
    }


def score(target, edge):
    errors = calibration(target, edge)
    return sum(errors["readout_error"]) + errors["cz_error"]


def validate_isa(circuit, target, pair, reference):
    """Compare the full logical operator, readout and ideal distribution after layout."""
    reduced = QuantumCircuit(2, global_phase=circuit.global_phase)
    measured = []
    for step in circuit.data:
        op = step.operation
        if op.name == "barrier":  # compiler directive, no physical instruction
            continue
        wires = tuple(circuit.find_bit(q).index for q in step.qubits)
        if not target.instruction_supported(op.name, wires, parameters=op.params):
            raise ValueError(f"Unsupported operation {op.name} on {wires}")
        local = [pair.index(i) for i in wires]  # reject unexpected routing outside this pair
        if op.name == "measure":
            measured.append((local[0], circuit.find_bit(step.clbits[0]).index))
        else:
            if measured:
                raise ValueError("Expected terminal measurements")
            reduced.append(op, local)
    if circuit.num_clbits != 2 or sorted(measured) != [(0, 0), (1, 1)]:
        raise ValueError(f"Unexpected readout map {measured}")
    # H ⊗ H fixes the Bell state, so probabilities alone cannot detect a lost
    # basis change. Include the phase recorded by the transpiler.
    if not np.allclose(Operator(reduced).data, reference.data, rtol=0, atol=1e-12):
        raise ValueError("Compiled operator differs from the reference circuit")
    ideal = Statevector.from_instruction(reduced).probabilities_dict()
    deviation = max(abs(float(ideal.get(key, 0)) - p) for key, p in EXPECTED.items())
    if not deviation <= 1e-12:
        raise ValueError(f"Ideal output differs from the expected Bell distribution by {deviation}")


def main():
    sources = verified_sources()
    backend = FakeTorino()
    target = backend.target
    # Select using only snapshot error estimates, before observing shot counts.
    best = min(target["cz"], key=lambda edge: (score(target, edge), edge))
    simulator = AerSimulator.from_backend(backend, method="density_matrix", max_parallel_threads=1)
    if simulator.options.noise_model.is_ideal():
        raise ValueError("Expected a nontrivial snapshot noise model")
    results = {
        "mode": "local Aer, density matrix, snapshot noise",
        "backend": backend.name,
        "snapshot": backend.properties().last_update_date.isoformat(),
        "versions": {p: version(p) for p in ("qiskit", "qiskit-qasm3-import", "qiskit-ibm-runtime", "qiskit-aer")},
        "source_sha256": {name: hashlib.sha256(data).hexdigest() for name, data in sources.items()},
        "ideal_probabilities": EXPECTED,
        "bit_order": "c[1]c[0]",
        "shots_per_circuit": SHOTS,
        "transpiler_seed": TRANSPILE_SEED,
        "layouts": [],
    }
    circuits = {name: qpy.load(io.BytesIO(convert("to-qiskit", "--from", "qasm", source=data)))[0]
                for name, data in sources.items()}
    references = {name: Operator(qasm3.loads(data.decode("utf-8")).remove_final_measurements(inplace=False))
                  for name, data in sources.items()}
    for index, pair in enumerate([(0, 1), best]):
        pm = generate_preset_pass_manager(
            backend=backend, initial_layout=list(pair), optimization_level=1, seed_transpiler=TRANSPILE_SEED
        )
        layout = {"physical_qubits": pair, **calibration(target, pair), "measurements": {}}
        for basis_index, (basis, circuit) in enumerate(circuits.items()):
            isa = pm.run(circuit)
            validate_isa(isa, target, pair, references[basis])
            seed = 532 + 2 * index + basis_index
            result = simulator.run(isa, seed_simulator=seed, shots=SHOTS).result()
            counts = result.get_counts()
            if sum(counts.values()) != SHOTS or counts.keys() - EXPECTED.keys():
                raise ValueError(f"Unexpected samples {counts}")
            layout["measurements"][basis] = {
                "simulator_seed": seed,
                "depth": isa.depth(),
                "instructions": dict(isa.count_ops()),
                "counts": {key: counts.get(key, 0) for key in EXPECTED},
                "agreement": (counts.get("00", 0) + counts.get("11", 0)) / SHOTS,
            }
        results["layouts"].append(layout)
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
