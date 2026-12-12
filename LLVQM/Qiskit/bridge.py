"""Translate between native QPY and the Lean adapter's circuit data."""

from importlib.metadata import PackageNotFoundError, version
import io
import json
import math
import re
import struct
import sys

MIN_QISKIT_VERSION = (2, 6, 3)


def require_qiskit_version():
    minimum = ".".join(map(str, MIN_QISKIT_VERSION))
    try:
        installed = version("qiskit")
    except PackageNotFoundError as err:
        raise ValueError(f"install Qiskit {minimum} or later in the Python environment used by llvqm") from err
    release = re.fullmatch(r"(\d+)\.(\d+)\.(\d+)(?:\.post\d+)?(?:\+[a-z0-9.]+)?", installed)
    if release is None or tuple(map(int, release.groups())) < MIN_QISKIT_VERSION:
        raise ValueError(f"llvqm requires a stable Qiskit release {minimum} or later (found {installed})")


def gate_classes(gates):
    return {
        "id": gates.IGate, "x": gates.XGate, "y": gates.YGate, "z": gates.ZGate,
        "h": gates.HGate, "s": gates.SGate, "sdg": gates.SdgGate,
        "t": gates.TGate, "tdg": gates.TdgGate, "sx": gates.SXGate,
        "rx": gates.RXGate, "ry": gates.RYGate, "rz": gates.RZGate,
        "p": gates.PhaseGate, "U": gates.UGate, "gphase": gates.GlobalPhaseGate,
        "cx": gates.CXGate, "cy": gates.CYGate, "cz": gates.CZGate,
        "ch": gates.CHGate, "swap": gates.SwapGate, "crx": gates.CRXGate,
        "cry": gates.CRYGate, "crz": gates.CRZGate, "cp": gates.CPhaseGate,
        "cu": gates.CUGate, "ccx": gates.CCXGate, "cswap": gates.CSwapGate,
    }


def bits(angle):
    value = float(angle)
    if not math.isfinite(value):
        raise ValueError("non-finite angle")
    return str(struct.unpack(">Q", struct.pack(">d", value))[0])


def angle(word):
    return struct.unpack(">d", struct.pack(">Q", int(word)))[0]


def read_qpy(qpy, circuit_type, measure_type, gates):
    programs = qpy.load(io.BytesIO(sys.stdin.buffer.read()))
    if len(programs) != 1 or not isinstance(programs[0], circuit_type):
        raise ValueError("expected exactly one QuantumCircuit in the QPY file")
    circuit = programs[0]
    if circuit.parameters:
        raise ValueError("bind all Qiskit circuit parameters before exporting QPY")
    if circuit.num_vars or circuit.num_stretches:
        raise ValueError("LLVQM IR 1 cannot express classical variables or stretches")

    names = {cls: name for name, cls in gate_classes(gates).items()}
    names.update({gates.U1Gate: "p", gates.U2Gate: "U", gates.U3Gate: "U",
                  gates.CU1Gate: "cp"})
    calls = []
    measured = {}
    if circuit.global_phase:
        calls.append({"name": "gphase", "angles": [bits(circuit.global_phase)], "wires": []})

    for instruction in circuit.data:
        op = instruction.operation
        cls = getattr(op, "base_class", type(op))
        if getattr(op, "condition", None) is not None:
            raise ValueError("LLVQM IR 1 cannot express conditional Qiskit operations")
        wires = [circuit.find_bit(q).index for q in instruction.qubits]
        if cls is measure_type:
            slot = circuit.find_bit(instruction.clbits[0]).index
            if slot in measured:
                raise ValueError("LLVQM IR 1 requires distinct measurement slots")
            measured[slot] = wires[0]
            continue
        if cls not in names or instruction.clbits:
            raise ValueError(f"unsupported Qiskit instruction '{op.name}' in LLVQM IR 1")
        if measured:
            raise ValueError("LLVQM IR 1 requires terminal measurements")
        if hasattr(op, "num_ctrl_qubits") and op.ctrl_state != (1 << op.num_ctrl_qubits) - 1:
            raise ValueError(f"open controls are unsupported for '{op.name}'")
        params = [math.pi / 2, *op.params] if cls is gates.U2Gate else op.params
        calls.append({"name": names[cls], "angles": [bits(a) for a in params], "wires": wires})

    if len(measured) != circuit.num_clbits:
        raise ValueError("LLVQM IR 1 requires a measurement for every Qiskit classical bit")
    print(json.dumps({
        "qubits": circuit.num_qubits,
        "gates": calls,
        "outputs": [measured[i] for i in range(circuit.num_clbits)],
    }))


def write_qpy(qpy, circuit_type, gates):
    data = json.load(sys.stdin)
    circuit = circuit_type(data["qubits"], len(data["outputs"]))
    classes = gate_classes(gates)
    for call in data["gates"]:
        name = call["name"]
        params = [angle(word) for word in call["angles"]]
        if name == "u3":
            # Qiskit's U3Gate has the matrix of LLVQM's U. Apply the phase
            # separately for each parameter to avoid overflowing their sum.
            for param in params:
                if param:
                    circuit.append(gates.GlobalPhaseGate(-param / 2), [])
            name = "U"
        circuit.append(classes[name](*params), call["wires"])
    for slot, wire in enumerate(data["outputs"]):
        circuit.measure(wire, slot)

    output = io.BytesIO()
    qpy.dump(circuit, output)
    sys.stdout.buffer.write(output.getvalue())


def main():
    require_qiskit_version()
    try:
        from qiskit import QuantumCircuit, qpy
        from qiskit.circuit import Measure, library
    except ImportError as err:
        raise ValueError(f"install Qiskit in the Python environment used by llvqm ({err})") from err

    if sys.argv[1] == "read":
        read_qpy(qpy, QuantumCircuit, Measure, library)
    else:
        write_qpy(qpy, QuantumCircuit, library)


if __name__ == "__main__":
    try:
        main()
    except Exception as err:
        print(f"Qiskit: {err}", file=sys.stderr)
        sys.exit(1)
