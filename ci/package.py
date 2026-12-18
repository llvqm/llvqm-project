"""Build a source archive with the locked manifests and no toolchain caches."""
from pathlib import Path
import hashlib
import sys
import tarfile

base = Path(__file__).resolve().parents[1]
out = Path(sys.argv[1])
root = "llvqm-1.0.0"
with tarfile.open(out,"w:gz") as archive:
    for name in ["LLVQM","LLVQM.lean","Main.lean","Tests.lean","LICENSE","NOTICE","README.md",
                 "lean-toolchain","lakefile.toml","lake-manifest.json","python","bin","examples",
                 "tests","native","ci","proofs","docs"]:
        def include(entry):
            if {".lake","__pycache__",".DS_Store"} & set(Path(entry.name).parts):
                return None
            return entry
        archive.add(base/name, arcname=f"{root}/{name}", filter=include)
print(hashlib.sha256(out.read_bytes()).hexdigest(),out)
