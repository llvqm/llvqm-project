OPENQASM 3.0;
include "stdgates.inc";
bit[3] llvqm_out;
sx $0;
rz(1.5707963267948966) $0;
sx $0;
llvqm_out[0] = measure $0;
if (llvqm_out[0]) {
  x $1;
  x $2;
} else {
}
llvqm_out[1] = measure $1;
llvqm_out[2] = measure $2;
