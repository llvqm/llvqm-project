"""Check the proof project's build inputs, theorem statements and definition bodies."""
import hashlib
import json
from pathlib import Path
import sys


# The lakefile decides what is built and where. The lockfile and toolchain
# decide which other code the audit trusts without replaying it.
CONFIGURATION = ("lake-manifest.json", "lakefile.toml", "lean-toolchain")


def configuration(root):
    return [(name, (root/name).read_bytes().decode("utf-8")) for name in CONFIGURATION]


def check(items, root, inventory="statements"):
    rows = [[name, hashlib.sha256(term.encode("utf-8")).hexdigest()] for name, term in items]
    if len(dict(rows)) != len(rows):
        raise ValueError(f"duplicate result in proof audit {inventory}")
    if inventory == "definitions":
        rows.sort()
    pin = root / f"{inventory}.json"
    expected = json.loads(pin.read_text()) if pin.exists() else []
    if not pin.exists() or rows != expected:
        proposed = root / ".lake" / f"{inventory}.actual.json"
        proposed.parent.mkdir(exist_ok=True)
        proposed.write_text("[\n  " + ",\n  ".join(map(json.dumps, rows)) + "\n]\n")
        old, new = dict(expected), dict(rows)
        changes = sorted(k for k in old.keys() | new.keys() if old.get(k) != new.get(k))
        details = ", ".join(changes[:12]) or "inventory order"
        raise ValueError(f"audited {inventory} changed ({details}), compare {pin} with {proposed}")
    return dict(rows)


if __name__ == "__main__":
    data = json.load(sys.stdin)
    checked, errors = {}, []
    root = Path(__file__).resolve().parent
    data["configuration"] = configuration(root)
    for key in ("configuration", "statements", "definitions"):
        try:
            checked[key] = check(data[key], root, key)
        except ValueError as exc:
            errors.append(str(exc))
    if errors:
        raise SystemExit("\n".join(errors))
    json.dump(checked, sys.stdout)
