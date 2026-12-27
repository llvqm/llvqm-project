"""Translate this example's simple module names to Ninja edges or make a fresh archive."""
from pathlib import Path
import subprocess
import sys
import tempfile


def scan(output, sources, members):
    # -M handles Lean imports, comments and cycles. The example's filenames
    # have no spaces or Make escapes, even when the project directory does.
    rules = subprocess.check_output(["llvqm", "-M", *sources], text=True)
    lines = ["ninja_dyndep_version = 1"]

    def edge(name, inputs):
        row = f"build {output.parent/name}: dyndep"
        if inputs:
            row += " | " + " ".join(str(output.parent/i) for i in inputs)
        lines.append(row)

    for rule in rules.splitlines():
        obj, _, *imports = rule.split()
        edge(obj.removesuffix(":"), imports)
    edge("libpair.aq", members)
    output.write_text("\n".join(lines) + "\n")


def archive(output, qar, members):
    # qar rcs updates an existing archive, retaining members that aren't
    # listed. Start from an empty directory and replace on success.
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        fresh = Path(tmp)/output.name
        subprocess.run([qar, "rcs", fresh, *(output.parent/m for m in members)], check=True)
        fresh.replace(output)


if __name__ == "__main__":
    action, destination, *args = sys.argv[1:]
    files = Path(__file__).with_name("members.txt").read_text().split()
    if not files or not set(files) <= {"Prepare.oq", "Read.oq"}:
        sys.exit("members.txt must list Prepare.oq, Read.oq or both")
    try:
        if action == "scan":
            scan(Path(destination), args, files)
        elif action == "archive":
            archive(Path(destination), *args, files)
        else:
            sys.exit("expected scan or archive")
    except subprocess.CalledProcessError as exc:
        sys.exit(exc.returncode)
    except OSError as exc:
        sys.exit(f"{exc}. Put the LLVQM bin directory containing llvqm and qar on PATH.")
