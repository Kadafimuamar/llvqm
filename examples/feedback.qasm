OPENQASM 3;
include "stdgates.inc";

qubit ancilla;
qubit[2] data;
bit flag;
bit[2] bits;

h ancilla;
cx ancilla, data;
rz(-pi/4) data[1];
barrier ancilla, data;
flag = measure ancilla;
if (flag == 0) {
  x data[0];
} else {
  sdg data[1];
  ry(pi/2) data[0];
}
reset ancilla;
bits = measure data;
