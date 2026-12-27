"""Exercise a Mac SDK against transferred host C, without running target tools."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE/"python"))
from llvqm import host_aot, macos
from llvqm.core import Error, invoke



def check(directory, output, sdk, arch, minimum):
    if sys.platform != "darwin":
        raise Error("the Mac target check requires a Mac with the command line tools")
    if not re.fullmatch(r"[0-9]+\.[0-9]+", minimum):
        raise Error("expected a deployment target such as 15.0")
    sdk = sdk.resolve()
    output = output.absolute()
    if (output.resolve().is_relative_to(directory.resolve()) or output.resolve().is_relative_to(sdk)
            or output.resolve().is_relative_to(host_aot.BUILD.resolve())):
        raise Error(f"refusing to overwrite host inputs or SDK: {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        work = Path(tmp).resolve()
        compiler, libs, flags, env = macos.tools(work, sdk, arch, minimum)
        app = work/"program"
        try:
            host_aot._link(directory, app, compiler, libs, flags, env)
        except Error as exc:
            failure = macos.explain(exc, arch, minimum)
            if failure is exc:
                raise
            raise failure from exc
        actual = invoke(["lipo", "-archs", app]).strip()
        load = invoke(["otool", "-l", app])
        if actual != arch or not re.search(r"^\s*minos " + re.escape(minimum) + "$", load, re.M):
            raise Error("Mach-O architecture or deployment target mismatch")
        shared = [s.strip().split(" (")[0] for s in invoke(["otool", "-L", app]).splitlines()[1:]]
        if not shared or not all(name.startswith(("/usr/lib/", "/System/Library/")) for name in shared):
            raise Error(f"unexpected dynamic dependencies: {shared}")
        report = dict(target=actual, minimum=minimum, bytes=app.stat().st_size, shared=shared,
                      static=[p.name for p in libs], toolchain=host_aot._toolchain())
        app.replace(output)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="generated C and modules.json from host_aot.generate")
    parser.add_argument("--sdk", type=Path, required=True, help="target Lean installation root")
    parser.add_argument("--arch", choices=("arm64", "x86_64"), required=True)
    parser.add_argument("--min-macos", default="15.0")
    parser.add_argument("-o", type=Path, required=True)
    args = parser.parse_args()
    try:
        print(json.dumps(check(args.directory, args.o, args.sdk, args.arch, args.min_macos)))
    except (Error, OSError) as exc:
        parser.exit(1, f"error: {exc}\n")
