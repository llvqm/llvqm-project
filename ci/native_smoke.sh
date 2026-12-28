#!/usr/bin/env bash
# Run the installed backend from an unrelated directory. No Python, Lake,
# compiler or network client is used by this test. Keep writes off the SDK.
set -euo pipefail
root=$1
test_dir=$2
layout=$3
case "$root" in /*) ;; *) echo 'need an absolute install root' >&2; exit 2 ;; esac
case "$test_dir" in /*) ;; *) echo 'need an absolute test directory' >&2; exit 2 ;; esac
case "$layout" in standalone|embedded) ;; *) exit 2 ;; esac
home=$(mktemp -d)
trap 'rm -rf -- "$home"' EXIT
mkdir -p "$test_dir" "$home/foreign/Qleisli" "$home/foreign/QPTL"
ln -s "$root/bin/llvqm" "$home/llvqm through link"
cp "$root/lib/lean/LLVQM.olean" "$home/foreign/Qleisli/Proof.olean"
cp "$root/lib/lean/LLVQM.olean" "$home/foreign/QPTL/Proof.olean"
cd "$test_dir"
cp "$root/examples/"{parity.llc,select.llc,bell.llq,adaptive.llq,host-v2.llc,first-hit-v2.llq} .
sed 's/true false/true true/' parity.llc > 'changed parity.llc'
sed 's/1)) false/1)) true/' select.llc > 'changed select.llc'
printf 'llc 1\ndef hidden := qubit\n#run (pure true : Circuit Bool)\n' > hidden.llc
printf 'llc 1\n#run (pure 4 : Circuit Nat)\n' > missing.llc
printf 'llc 1\n#run (pure true : Circuit Bool)\n#run (pure false : Circuit Bool)\n' > duplicate.llc
printf 'llc 1\n#run (pure (true,false) : Circuit (Bool × Bool))\n' > ordered.llc
printf 'previous bytes\n' > previous.llcir

invoke() {
    local want=$1 pattern=$2 status=0
    shift 2
    /usr/bin/env -i HOME="$home" PATH="" LEAN_PATH="$home/foreign" LEAN_SYSROOT=/absent \
        LLVM_BIN=/absent LLVQM_PYTHON=/absent PYTHONHOME=/absent LLVQM_OUTPUT=/absent \
        "$home/llvqm through link" "$@" >stdout.txt 2>stderr.txt || status=$?
    local out err data
    out=$(<stdout.txt)
    err=$(<stderr.txt)
    data=$out
    if [[ $want != 0 ]]; then data=$err; fi
    if [[ $want != "$status" || "$data" != $pattern ||
          ( "$pattern" == "*" && -z "$data" ) ||
          ( "$want" == 0 && -n "$err" ) || ( "$want" != 0 && -n "$out" ) ]]; then
        printf 'failed (%s instead of %s) %s\n%s\n%s\n' "$status" "$want" "$*" "$out" "$err" >&2
        exit 1
    fi
    local command="$*"
    printf '%s %s %s\n' "$layout" "$status" "${command//"$home"/HOME}"
}

invoke 0 '*"python":false*' --version --json
for name in parity select; do
    invoke 0 1 run "$name.llc"
    invoke 0 0 run "changed $name.llc"
    invoke 0 '' compile "changed $name.llc" -o "$name.llcir"
    invoke 0 'valid: 0 qubits, 1 block' verify "$name.llcir"
    invoke 2 '*evaluated result*' run "$name.llcir"
done
invoke 0 10 run ordered.llc
invoke 0 '{"bits":\[true,false\]}' run ordered.llc --json
invoke 1 '*LLC 1*' compile hidden.llc -o previous.llcir
invoke 1 '*Readout*' compile missing.llc -o previous.llcir
invoke 1 '*' compile duplicate.llc -o previous.llcir
[[ $(<previous.llcir) == 'previous bytes' ]]
invoke 0 '' compile bell.llq -o 'saved bell.llqir'
invoke 0 'valid: 2 qubits, 1 block' verify 'saved bell.llqir'
invoke 0 11 run 'saved bell.llqir' --samples .25,.25
invoke 0 111 run adaptive.llq --samples .25,.75,.25,.75
invoke 0 1 run first-hit-v2.llq --inputs '{"want":true}' --samples .25,.75
invoke 0 1 run host-v2.llc --inputs '{"n":"21"}'
invoke 3 '*step_limit*' run host-v2.llc --inputs '{"n":"21"}' --max-steps 0 --json
for name in Qleisli QPTL; do
    printf 'llc 1\nimport %s.Proof\n#run (pure true : Circuit Bool)\n' "$name" > "leak-$name.llc"
    invoke 1 '*unresolved module*' verify "leak-$name.llc"
done
if [[ $layout == embedded ]]; then
    [[ ! -e "$root/lean" && -f "$root/../../lean/bin/lean" ]]
    invoke 1 '*qualified module inventory*' run parity.llc -I "$home/foreign"
fi
printf '%s offline checks passed\n' "$layout"
