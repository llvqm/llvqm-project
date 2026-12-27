"""LLVQM ABI v1. Check the graph from Lean before elaborating a consumer."""
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile

from .artifacts import strict_json
from .core import BUILD, Error, VERSION
from .objects import Object, source_id

SCHEMA = "llvqm.abi/1"
_FRONTENDS = {"llc1": ["LLVQM", "ClassicalFrontend"], "llc2": ["LLVQM", "Control", "Frontend"],
              "llq2": ["LLVQM", "Control", "Frontend"]}
_DIGEST = re.compile("sha256:[0-9a-f]{64}")
_PARTS = ("olean", "olean.server", "olean.private", "ir.sig", "ir")
_LEAN_SUFFIXES = tuple("." + part for part in _PARTS) + (".so", ".dylib", ".dll")


def _features(dialect):
    return [] if dialect == "lean" else ["llvqm.ir/" + dialect[-1]]


def check_dialect(dialect, objects):
    versions = {item["index"]["dialect"][-1] for item in objects
                if "index" in item and item["index"]["dialect"] != "lean"}
    if dialect and dialect != "lean":
        versions.add(dialect[-1])
    if len(versions) > 1:
        names = ", ".join(f"{item['file']} ({item['index']['dialect']})" for item in objects
                          if "index" in item and item["index"]["dialect"] != "lean")
        raise Error(f"cannot mix version 1 and version 2 modules: {names}")


def _sha(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def inventory_digest(records, tag=b"llvqm.profile/1\0"):
    h = hashlib.sha256(tag)
    for name, digest in sorted(records.items()):
        raw = name.encode("utf-8")
        h.update(len(raw).to_bytes(4, "big"))
        h.update(raw)
        h.update(bytes.fromhex(digest))
    return "sha256:" + h.hexdigest()


def _toolchain(prefix, *, cache_write=True):
    """Cache the large installed Lean inventory, never project or user modules."""
    def fail(exc):
        raise exc

    files = {"bin/lean": prefix/"bin/lean"}
    for base, _, names in os.walk(prefix/"lib/lean", onerror=fail):
        # Compute the relative directory once. Constructing two Path objects
        # and walking their parents for every Lean artifact dominates a warm
        # inventory scan. Keep the same portable names and per-file checks.
        directory = os.path.relpath(base, prefix).replace(os.sep, "/") + "/"
        for name in names:
            if name.endswith(_LEAN_SUFFIXES):
                files[directory + name] = os.path.join(base, name)
    if "lib/lean/Init.olean" not in files:
        raise Error(f"incomplete Lean installation at {prefix}")
    # Stat identity only invalidates the cache. It never enters an ABI digest.
    stamp = hashlib.sha256()
    for name, path in sorted(files.items()):
        s = os.stat(path)
        stamp.update(repr((name, s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)).encode())
    key = stamp.hexdigest()
    cache = BUILD/"llvqm-lean-inventory-v1.json"
    try:
        data = json.loads(cache.read_bytes())
        hashes = data["files"]
        if (data["stamp"] == key and hashes.keys() == files.keys()
                and data["digest"] == inventory_digest(hashes)):
            return hashes
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        pass
    hashes = {name: _sha(path) for name, path in files.items()}
    if not cache_write:
        return hashes
    try:
        with tempfile.TemporaryDirectory(dir=BUILD) as tmp:
            staged = Path(tmp)/"inventory"
            staged.write_text(json.dumps(dict(stamp=key, files=hashes, digest=inventory_digest(hashes))))
            staged.replace(cache)
    except OSError:
        pass  # A read-only SDK can still compile and check objects.
    return hashes


def _parts(row):
    data, ir = row["artifacts"]
    return dict(zip(_PARTS[:len(data)] + _PARTS[3:3+len(ir)], data + ir, strict=True))


def _artifact(row):
    parts = _parts(row)
    if len(parts) == 1:
        return "sha256:" + _sha(parts["olean"])
    return inventory_digest({ext: _sha(p) for ext, p in parts.items()}, b"llvqm.parts/1\0")


def validate_manifest(row, profile, lean, dialect="llq1"):
    """Reject ill-typed fields, including duplicate JSON keys and booleans as versions."""
    doc = strict_json(row["manifest"].encode("utf-8"))
    return validate_record(doc, row["module"], row["imports"], dialect, profile=profile, lean=lean)


def validate_record(doc, module, imports, dialect, *, profile=None, lean=None):
    """Check the recorded ABI in isolation or against the linker's actual SDK."""
    schema = doc.get("schema") if isinstance(doc, dict) else None
    if schema != SCHEMA:
        raise Error(f"unsupported ABI schema, expected {SCHEMA}, got {schema!r}")
    if type(doc.get("minor")) is not int or doc["minor"] < 0:
        raise Error("invalid ABI minor version")
    if doc.get("module") != module:
        raise Error(f"ABI module mismatch, expected {module}, got {doc.get('module')}")
    if _FRONTENDS.get(dialect, ["LLVQM"]) not in imports:
        raise Error("missing LLVQM SDK import in ABI v1 module")
    producer = doc.get("producer")
    if not isinstance(producer, dict) or not all(
            isinstance(producer.get(k), str) and producer[k] for k in ("lean", "llvqm")):
        raise Error("invalid ABI producer")
    if lean is not None and producer["lean"] != lean:
        raise Error(f"Lean version mismatch, expected {producer['lean']}, got {lean}")
    if profile is not None and doc.get("profile") != profile:
        raise Error(f"ABI profile mismatch, expected {doc.get('profile')}, got {profile}")
    if not isinstance(doc.get("profile"), str) or not _DIGEST.fullmatch(doc["profile"]):
        raise Error("invalid ABI profile")
    features = doc.get("requires")
    supported = _features(dialect)
    if (not isinstance(features, list) or not all(isinstance(x, str) for x in features)
            or len(set(features)) != len(features) or set(features) != set(supported)):
        raise Error(f"unsupported ABI requirements {features!r}, supported {supported!r}")
    if not isinstance(doc.get("imports"), list):
        raise Error("invalid ABI imports")
    seen = set()
    for dep in doc["imports"]:
        name = dep.get("module") if isinstance(dep, dict) else None
        if (not isinstance(name, list) or not name or not all(isinstance(x, str) and x for x in name)
                or tuple(name) in seen or dep.get("kind") not in ("oq", "olean")
                or not isinstance(dep.get("digest"), str) or not _DIGEST.fullmatch(dep["digest"])):
            raise Error(f"invalid or duplicate ABI import {dep!r}")
        seen.add(tuple(name))
    return doc


def _check_callbacks(item, declarations):
    """For exported definitions compare the resolved constant and type
    against the defining module as well as the pinned import graph. Private
    callbacks and ordinary .olean constants are checked by Lean itself."""
    for control in item.get("index", {}).get("controls", []):
        for host in control["hosts"]:
            key = (tuple(host["module"]), host["name"])
            if key in declarations and host["type"] != declarations[key]:
                raise Error(f"host signature mismatch for {control['name']} → {host['name']} "
                            f"in {'.'.join(key[0])}, expected {host['type']}, got {declarations[key]}")


class Session:
    """Keep one profile and one identity per module across a multi-stage invocation."""

    def __init__(self, allow_legacy=False, *, dependencies=None, temps=None, debug=False, cache_write=True,
                 track=False):
        self.debug = debug
        self.track = debug or track
        self.cache_write = cache_write
        self.dependencies = dependencies
        self.temps = temps
        self.allow_legacy = allow_legacy
        self.pinned = {}
        self.inventory = None
        self.profile = None
        self.debug_files = {}
        self.sources = {}
        self.source_lines = {}
        self.owner = None
        self.selection = None

    def _profile(self, graph, sdk):
        if self.inventory is None:
            self.inventory = _toolchain(Path(graph["sysroot"]), cache_write=self.cache_write)
        records = self.inventory.copy()
        for field in ("lean", "commit", "target"):
            records["build/" + field] = hashlib.sha256(graph[field].encode()).hexdigest()
        for row in sdk:
            name = "sdk/" + "/".join(row["module"])
            for ext, path in _parts(row).items():
                records[name + "." + ext] = _sha(path)
        profile = inventory_digest(records)
        if self.profile is not None and self.profile != profile:
            raise Error(f"ABI profile changed during build: {self.profile} → {profile}")
        self.profile = profile
        return records

    def check(self, graph, *, emit=False, inventory=False, dialect=None):
        self.debug_files = {}
        if self.temps:
            self.temps.inputs.update(Path(row["file"]).resolve() for row in graph["modules"]
                                     if row["kind"] != "sdk" and "archives" not in row)
        rows = {tuple(row["module"]): row for row in graph["modules"]}
        if not (emit or inventory or any(r["kind"] == "oq" or r["manifest"] is not None
                                         for r in rows.values())):
            return None
        # Only the implicit LLVQM import and its SDK closure define this profile.
        sdk = set()
        pending = [("LLVQM",)]
        while pending:
            key = pending.pop()
            if key in sdk or key not in rows:
                continue
            row = rows[key]
            if row["kind"] != "sdk":
                raise Error(f"unexpected LLVQM SDK dependency: {row['chain']}")
            sdk.add(key)
            pending.extend(map(tuple, row["imports"]))
        if ("LLVQM",) not in sdk:
            raise Error("missing LLVQM SDK in ABI preflight")
        records = self._profile(graph, (rows[k] for k in sdk))
        if inventory:
            return dict(profile=self.profile, records=records)

        actual, indexed = {}, {}
        for key, row in rows.items():
            if key in sdk:
                continue
            kind = "oq" if row["kind"] == "oq" else "olean"
            if row.get("index") is not None:
                try:
                    obj = Object.parse(Path(_parts(row)["olean"]).read_bytes(), row)
                except Error as exc:
                    raise Error(f"{row['chain']}: {exc}, rebuild {row['file']} from source") from exc
                indexed[key] = dict(index=obj.index, digest=obj.digest, linkDigest=obj.link_digest)
                if obj.debug_file or key in self.sources:
                    self.debug_files[source_id(key)] = self.sources.get(key, obj.debug_file)
                identity = obj.link_digest
            else:
                identity = _artifact(row)
            record = dict(module=row["module"], kind=kind, digest=identity)
            if self.pinned.setdefault(key, record) != record:
                raise Error(f"ABI dependency changed during build: {row['chain']}")
            actual[key] = record

        def dependencies(imports):
            # Unmarked Lean modules have no checked manifest of their own.
            # Include their complete external closure in the nearest .oq.
            result = {}
            todo = list(map(tuple, imports))
            while todo:
                key = todo.pop()
                if key in result or key not in actual:
                    continue
                result[key] = actual[key]
                if actual[key]["kind"] == "olean":
                    todo.extend(map(tuple, rows[key]["imports"]))
            return result

        declarations = {(key, d["name"]): d["type"] for key, item in indexed.items()
                        for d in item["index"]["declarations"]}
        checked = []
        for key, row in reversed(list(rows.items())):
            if key not in actual:
                continue
            if row["manifest"] is None:
                if row["kind"] != "oq":
                    continue
                if not self.allow_legacy or row.get("archives"):
                    raise Error(f"{row['chain']}: legacy .oq without ABI manifest, rebuild {row['file']} from source")
                print(f"qlink: warning: unverified legacy .oq: {row['file']}", file=sys.stderr)
                continue
            chain = row["chain"]
            try:
                item = indexed.get(key, dict(digest=actual[key]["digest"]))
                mode = item.get("index", {}).get("dialect", "llq1")
                doc = validate_manifest(row, self.profile, graph["lean"], mode)
                expected = {tuple(dep["module"]): dep for dep in doc["imports"]}
                resolved = dependencies(row["imports"])
                for dep in sorted(expected.keys() | resolved.keys()):
                    want, got = expected.get(dep), resolved.get(dep)
                    if not want or not got or any(want[k] != got[k] for k in ("kind", "digest")):
                        target = ".".join(dep)
                        chain += " → " + target
                        raise Error(f"ABI import mismatch for {target}, expected {want}, got {got}")
                _check_callbacks(item, declarations)
            except Error as exc:
                raise Error(f"{chain}: {exc}, rebuild {row['file']} from source") from exc
            checked.append(dict(file=row["file"], manifest=doc, **item))
        if dialect:
            check_dialect(dialect, checked)
        if emit:
            deps = dependencies(graph["imports"])
            return dict(schema=SCHEMA, minor=0, module=graph["module"],
                        producer=dict(llvqm=VERSION, lean=graph["lean"]), profile=self.profile,
                        imports=[deps[key] for key in sorted(deps)], requires=_features(dialect or "llq1"))
        return dict(schema=SCHEMA, profile=self.profile, objects=checked)
