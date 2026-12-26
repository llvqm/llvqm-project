OPENQASM 3.0;
include "stdgates.inc";
bit[2] llvqm_out;
sx $0;
rz(1.5707963267948966) $0;
sx $0;
llvqm_out[0] = measure $0;
if (llvqm_out[0]) {
  sx $1;
  rz(1.5707963267948966) $1;
  sx $1;
  x $1;
} else {
  sx $1;
  rz(1.5707963267948966) $1;
  sx $1;
}
llvqm_out[1] = measure $1;
