"""Check the complete ordered theorem list and SHA-256 of each Lean type."""
import hashlib
import json
from pathlib import Path
import sys


def check(statements, root):
    rows = [[name, hashlib.sha256(kernel_type.encode("utf-8")).hexdigest()]
            for name, kernel_type in statements]
    if len(dict(rows)) != len(rows):
        raise ValueError("duplicate result in proof audit")
    pin = root / "statements.json"
    if not pin.exists() or rows != json.loads(pin.read_text()):
        proposed = root / ".lake" / "statements.actual.json"
        proposed.parent.mkdir(exist_ok=True)
        proposed.write_text("[\n  " + ",\n  ".join(map(json.dumps, rows)) + "\n]\n")
        raise ValueError(f"audited results or statements changed, compare {pin} with {proposed}")
    return dict(rows)


if __name__ == "__main__":
    json.dump(check(json.load(sys.stdin), Path(__file__).resolve().parent), sys.stdout)
