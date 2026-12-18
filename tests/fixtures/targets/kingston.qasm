OPENQASM 3.0;
include "stdgates.inc";
bit[2] c;
x $0;
cz $0, $1;
c[0] = measure $0;
if (c[0]) {
  sx $1;
}
c[1] = measure $1;
