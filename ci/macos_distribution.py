"""Build or inspect a flat LLVQM installer. No submission or installation on build hosts."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import platform
import plistlib
import shutil
import stat
import subprocess
import tarfile
import tempfile
from xml.etree import ElementTree

import macos_rehearsal as mac
import native_bundle as nb
from native_bundle import package, require, sha

TARGET = {"macos-arm64": "aarch64-apple-darwin", "macos-x86_64": "x86_64-apple-darwin"}
LIBRARIES = (*(f"lean/lib/lean/{name}.dylib" for name in nb.SHARED), "lib/libllvqm_LLVQM.dylib")
TOOLS = ("lean/bin/lean", "bin/llvqm-link", "bin/llvqm-checker", "bin/llvqm")
IMAGES = (*LIBRARIES, *TOOLS, nb.CHECKER)
SCHEMA = "llvqm.macos-product/1"
MINIMUM = "15.0"


def name(host):
    return f"{package.ROOT}-{host}.pkg"


def header(host, *, preview=False):
    require(host in TARGET, "expected a Mac target")
    cpu = nb.HOSTS[host][1]
    product = "LLVQM-Preview" if preview else "LLVQM"
    prefix = "org.llvqm.preview" if preview else "org.llvqm.cli"
    return dict(identifier=f"{prefix}.{cpu.replace('_', '-')}", version=package.VERSION,
                location=f"/Library/{product}/{package.VERSION}/{cpu}", architecture=cpu, minimum=MINIMUM)


def capabilities(manifest):
    return dict(manifest["capabilities"], layout="standalone", installation=manifest["identity"],
                componentSha256=manifest["component"]["sha256"])


def verify_images(root, manifest, host, team=None):
    require(set(manifest["images"]) == set(IMAGES), "unexpected native image inventory")
    require(all(row["cpu"] == nb.HOSTS[host][1] for row in manifest["images"].values()), "wrong Mac CPU")
    # The six shell launchers are ordinary scripts, not Mach-O signing targets.
    executable = {path for path, row in manifest["component"]["files"].items() if row["mode"] == 0o755}
    executable.update("lean/"+path for path, row in manifest["common"]["files"].items()
                      if row["mode"] == 0o755)
    require(executable == set(IMAGES) | {"bin/"+name for name in nb.LAUNCHERS}, "unexpected executable")
    if team is not None:
        for path in IMAGES:
            mac.verify_code(root/path, None, team)


def reseal(root, before, sign, source=package.BASE):
    """Sign dependencies first, bind their *signed* hashes in the native verifier, then sign it."""
    host = before["identity"]["platform"]
    verify_images(root, before, host)
    for path in (*LIBRARIES, *TOOLS):
        sign(root/path)
    common = nb.table(nb.tree(root/"lean"), "lean")
    files = nb.tree(root, component=True)
    del files[nb.CHECKER]
    identity = dict(before["identity"], sharedSha256=common["sha256"], payloadSha256=nb.inventory_hash(files),
                    executableSha256=files["bin/llvqm"]["sha256"])
    build = package.sha(nb.canonical(identity))
    env = dict(PATH="/usr/bin:/bin:/usr/sbin:/sbin", MACOSX_DEPLOYMENT_TARGET=MINIMUM)
    with tempfile.TemporaryDirectory(dir=root.parent) as scratch:
        nb.compile_inventory(source, root, identity, build, dict(env, TMPDIR=scratch))
    sign(root/nb.CHECKER)
    component = nb.table(nb.tree(root, component=True), ".")
    for old, new, prefix in ((before["common"], common, "lean/"), (before["component"], component, "")):
        require(old["files"].keys() == new["files"].keys(), "file set changed during signing")
        changed = {prefix+k for k, row in new["files"].items() if old["files"][k] != row}
        expected = set(IMAGES) & {prefix+k for k in new["files"]}
        require(changed == expected, "unexpected signed file set")
    updated = dict(before["capabilities"], buildId=build, executableSha256=identity["executableSha256"])
    result = dict(before, identity=identity, buildId=build, common=common, component=component,
                  capabilities=updated, images=nb.dynamic_images(root, host))
    for path in (*LIBRARIES, *TOOLS):
        require(before["images"][path] == result["images"][path], "image dependencies changed during signing")
    nb.save(root/"BUNDLE.json", result)
    return result


def package_product(root, product, work, meta):
    for folder, _, _ in os.walk(root):
        Path(folder).chmod(0o755)
    component = work/"LLVQM.pkg"
    mac.pack(root, meta, component)
    requirements = work/"product.plist"
    requirements.write_bytes(plistlib.dumps(dict(arch=[meta["architecture"]], os=[meta["minimum"]])))
    mac.run("/usr/bin/productbuild", "--product", requirements, "--package", component, product)


def product_payload(folder, meta):
    require({p.name for p in folder.iterdir()} == {"LLVQM.pkg", "Distribution"} and
            not (folder/"Distribution").is_symlink(), "unexpected files in product")
    dist = ElementTree.parse(folder/"Distribution").getroot()
    options = dist.findall("options")
    versions = dist.findall("volume-check/allowed-os-versions/os-version")
    require(dist.tag == "installer-gui-script" and len(options) == 1
            and options[0].get("hostArchitectures") == meta["architecture"]
            and options[0].get("require-scripts") == "false" and len(dist.findall("volume-check")) == 1
            and len(versions) == 1 and versions[0].attrib == {"min": meta["minimum"]},
            "unexpected installer host or minimum macOS")
    refs = [ref for ref in dist.findall("pkg-ref") if (ref.text or "").strip()]
    require(len(refs) == 1 and refs[0].text.strip() == "#LLVQM.pkg"
            and refs[0].get("id") == meta["identifier"] and refs[0].get("version") == meta["version"]
            and all(ref.get("id") == meta["identifier"] for ref in dist.findall(".//pkg-ref"))
            and not dist.findall(".//script"), "unexpected component or installer script")
    component = folder/"LLVQM.pkg"
    require(not component.is_symlink() and {p.name for p in component.iterdir()} == {"PackageInfo", "Bom", "Payload"},
            "unexpected installer content")
    header = ElementTree.parse(component/"PackageInfo").getroot()
    require(header.tag == "pkg-info" and header.get("identifier") == meta["identifier"]
            and header.get("version") == meta["version"] and header.get("install-location") == meta["location"]
            and header.find("scripts") is None, "unexpected component header")
    return component/"Payload"


def verify_bom(root, manifest, listing):
    files = {**manifest["component"]["files"],
             **{"lean/"+name: row for name, row in manifest["common"]["files"].items()},
             "BUNDLE.json": {"mode": 0o644}}
    dirs = {p.as_posix() for name in files for p in Path(name).parents}
    modes = {name: stat.S_IFREG | row["mode"] for name, row in files.items()}
    modes.update({name: stat.S_IFDIR | 0o755 for name in dirs})
    expect = [f"{name if name == '.' else './'+name}\t{mode:o}\t0\t0" for name, mode in modes.items()]
    require(sorted(listing.splitlines()) == sorted(expect), "installer paths, modes or ownership differ")
    for name in dirs:
        require((root/name).lstat().st_mode == stat.S_IFDIR | 0o755, "inaccessible installation directory")


def inspect_product(product, work, host, meta, manifest_sha, team=None):
    expanded = work/"expanded"
    mac.run("/usr/sbin/pkgutil", "--expand-full", product, expanded)
    root = product_payload(expanded, meta)
    require(sha(root/"BUNDLE.json") == manifest_sha, "installer contains a different manifest")
    manifest = nb.inspect_bundle(root, host)
    verify_images(root, manifest, host, team)
    verify_bom(root, manifest, mac.run("/usr/bin/lsbom", "-p", "fmug", root.parent/"Bom"))
    return root, manifest


def approved_input(args, work):
    host, src = args.host, args.input
    record_file = src/"record.json"
    raw = record_file.read_bytes()
    require(not record_file.is_symlink() and package.sha(raw) == args.record_sha256, "build record changed")
    data = json.loads(raw)
    identity = data["identity"]
    require(host == data["host"] == identity["platform"] and data["apple"] == "pending"
            and data["releaseEligible"] is False and identity["sdkArchiveVerified"] is True
            and identity["version"] == package.VERSION and identity["revision"] == args.revision
            and identity["leanTarget"].startswith(nb.HOSTS[host][1]+"-apple-darwin")
            and data["archiveSha256"] == args.archive_sha256 and data["sourceArchive"] == package.NAME,
            "wrong native build, SDK or source")
    mac.check_revision(args.revision)
    require(package.check(src/package.NAME) == identity["sourceSha256"], "approved source differs")
    require(sha(src/"capabilities.json") == data["capabilitiesSha256"], "capabilities changed")
    archive = src/(nb.archive_name(host)+".tar.gz")
    staged = work/archive.name
    require(archive.is_file() and not archive.is_symlink(), "invalid native input")
    shutil.copyfile(archive, staged)
    root = nb.unpack_for_inspection(staged, data, work/"native", host)
    manifest = json.loads((root/"BUNDLE.json").read_bytes())
    require(capabilities(manifest) == json.loads((src/"capabilities.json").read_bytes()), "capabilities differ")
    verify_images(root, manifest, host)
    return root, manifest


def verify_inputs(data, src):
    mac.check_revision(data["revision"])
    record = data["record"]
    source = src/package.NAME
    capabilities_file = src/"capabilities.json"
    require(record["sourceArchive"] == source.name and not source.is_symlink()
            and package.check(source) == record["identity"]["sourceSha256"], "source differs from the candidate")
    require(not capabilities_file.is_symlink() and sha(capabilities_file) == record["capabilitiesSha256"],
            "changed capability record")


def launch(root, work, manifest):
    """Exercise the bundled Lean frontend and its dylibs as well as the driver."""
    def offline(*args):
        return nb.run(root/"bin/llvqm", *args, cwd=work, env={"PATH": ""})
    require(json.loads(offline("--version", "--json")) == capabilities(manifest), "unexpected CLI capabilities")
    require(offline("run", root/"examples/parity.llc") == "1", "CLI failed on source")
    require(offline("run", root/"examples/bell.llq", "--samples", ".25,.25") == "11", "Bell launch failed")


def release_host(revision, host):
    env = os.environ
    repo = "llvqm/llvqm-project"
    require(env.get("GITHUB_ACTIONS") == "true" and env.get("GITHUB_EVENT_NAME") == "workflow_dispatch"
            and env.get("GITHUB_REPOSITORY") == repo and env.get("GITHUB_REF") == "refs/heads/main"
            and env.get("GITHUB_WORKFLOW_REF") == repo+"/.github/workflows/macos-distribution.yml@refs/heads/main"
            and env.get("GITHUB_SHA") == revision and env.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and host in TARGET and nb.platform_id() == host, "use the protected native distribution workflow")


def prepare(args, *, credentials=None):
    require(platform.system() == "Darwin", "run on macOS")
    signing = args.action == "sign"
    if signing:
        release_host(args.revision, args.host)
        require(credentials is not None, "protected signing credentials required")
    else:
        require(args.action == "preview", "unknown installer operation")
    out = args.output.resolve()
    require(not os.path.lexists(out), "choose a new output directory")
    out.parent.mkdir(parents=True, exist_ok=True)
    host = args.host
    meta = header(host, preview=not signing)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        work = Path(tmp)
        root, manifest = approved_input(args, work)
        original = manifest["buildId"]
        result = work/"result"
        result.mkdir(mode=0o700)
        team = None
        if signing:
            with credentials() as (team, application, installer):
                mac.verify_identity_access(application, installer, None)

                def sign_image(path):
                    mac.run("/usr/bin/codesign", "--force", "--timestamp", "--options", "runtime",
                            "--sign", application, path, private=True)
                    mac.verify_code(path, application, team)

                manifest = reseal(root, manifest, sign_image)
                unsigned = work/"unsigned.pkg"
                package_product(root, unsigned, work, meta)
                product = result/"distribution.signed.pkg"
                mac.run("/usr/bin/productsign", "--timestamp", "--sign", installer, unsigned, product, private=True)
                mac.verify_installer(product, installer)
        else:
            # Ad hoc signatures do not have the Team ID required by library validation.
            def preview_image(path):
                mac.run("/usr/bin/codesign", "--force", "--timestamp=none", "--sign", "-",
                        "--identifier", "org.llvqm.preview."+path.name, path)
                mac.run("/usr/bin/codesign", "--verify", "--strict", path)

            manifest = reseal(root, manifest, preview_image)
            product = result/"preview.pkg"
            package_product(root, product, work, meta)
        digest = sha(product)
        manifest_sha = sha(root/"BUNDLE.json")
        payload, after = inspect_product(product, work, host, meta, manifest_sha, team)
        require(after == manifest and sha(product) == digest, "packaging changed the installation")
        native = nb.platform_id() == host
        observed = capabilities(after)
        if native:
            launch(payload, work, after)
        nb.save(result/"capabilities.json", observed)
        shutil.copyfile(args.input/package.NAME, result/package.NAME)
        require(package.check(result/package.NAME) == after["identity"]["sourceSha256"], "source changed")
        record = nb.describe(payload, after, product, result/"capabilities.json", "pending")
        receipt = dict(schema=SCHEMA, stage="distribution-signing" if signing else "preview",
                       revision=args.revision, target=TARGET[host], host=host, package=meta,
                       inputRecordSha256=args.record_sha256, inputArchiveSha256=args.archive_sha256,
                       inputBuildId=original, images=list(IMAGES), nativeCapabilities=native,
                       developerID="verified" if signing else "pending", installation="pending",
                       notarization="pending", releaseEligible=False, record=record)
        if signing:
            receipt.update(signedSha256=digest, teamSha256=package.sha(team.encode("ascii")))
        mac.write(result/("signing.json" if signing else "preview.json"), receipt)
        result.rename(out)
    return receipt


def verify_signed(data, product, work, cpu, team):
    host, record = data["host"], data["record"]
    require(data["stage"] == "distribution-signing" and data["schema"] == SCHEMA and TARGET[host] == data["target"]
            and nb.HOSTS[host][1] == cpu and data["images"] == list(IMAGES) and data["package"] == header(host)
            and data["teamSha256"] == package.sha(team.encode("ascii"))
            and data["nativeCapabilities"] is True and data["releaseEligible"] is False
            and record["name"] == "distribution.signed.pkg" and record["archiveBytes"] > 0
            and record["archiveSha256"] == data["signedSha256"] and record["host"] == host
            and record["identity"]["revision"] == data["revision"] and record["apple"] == "pending"
            and record["identity"]["sdkArchiveVerified"] is True and record["releaseEligible"] is False,
            "wrong signed distribution record")
    root, manifest = inspect_product(product, work, host, data["package"], record["manifestSha256"], team)
    nb.save(work/"capabilities.json", capabilities(manifest))
    expected = nb.describe(root, manifest, product, work/"capabilities.json", "pending")
    for field in ("name", "archiveBytes", "archiveSha256"):
        expected.pop(field)
    require(all(record[key] == value for key, value in expected.items()), "different distribution inventory")


def final_payload(data, source_dir, product, receipt):
    """Prepare the four public inputs only. Keep submission details and logs private."""
    out = product.parent
    record = data["record"]
    for key, filename in (("capabilitiesSha256", "capabilities.json"), ("sourceSha256", package.NAME)):
        path = out/filename
        shutil.copyfile(source_dir/filename, path)
        require(sha(path) == (record if key in record else record["identity"])[key], "changed build input")
    apple = dict(product=data["package"], teamSha256=data["teamSha256"], submittedSha256=data["signedSha256"],
                 stapledSha256=receipt["stapledSha256"], notarization=receipt["notarization"],
                 stapler=receipt["stapler"], gatekeeper=receipt["gatekeeper"],
                 signingSha256=receipt["signingSha256"], notaryLogSha256=receipt["notaryLogSha256"],
                 inputRecordSha256=data["inputRecordSha256"], inputArchiveSha256=data["inputArchiveSha256"])
    nb.save(out/"record.json", dict(record, name=product.name, archiveSha256=receipt["stapledSha256"],
                                   archiveBytes=product.stat().st_size, apple=apple))


def install_product(product, record, work):
    """Install only the approved ticketed product on an empty, disposable native runner."""
    host = nb.platform_id()
    require(host in TARGET and host == record["host"] and product.name == name(host), "wrong native installer")
    require(os.environ.get("GITHUB_ACTIONS") == "true" and os.environ.get("GITHUB_REF") == "refs/heads/main"
            and os.environ.get("GITHUB_EVENT_NAME") == "workflow_dispatch"
            and os.environ.get("GITHUB_SHA") == record["identity"]["revision"]
            and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted",
            "use a fresh hosted Mac on the reviewed main commit")
    meta = header(host)
    apple = record["apple"]
    require(apple["product"] == meta and sha(product) == record["archiveSha256"] == apple["stapledSha256"]
            and product.stat().st_size == record["archiveBytes"], "unexpected final installer")
    installed = Path(meta["location"])
    require(not os.path.lexists(installed) and installed.resolve() == installed, "installer location occupied")
    require(meta["identifier"] not in mac.run("/usr/sbin/pkgutil", "--pkgs").splitlines(), "existing receipt")
    _, team = mac.verify_installer(product, None)
    require(package.sha(team.encode("ascii")) == apple["teamSha256"], "different installer team")
    mac.run("/usr/bin/xcrun", "stapler", "validate", product, private=True)
    mac.run("/usr/sbin/spctl", "--assess", "--type", "install", product, private=True)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        root, manifest = inspect_product(product, Path(tmp), host, meta, record["manifestSha256"], team)
        require(manifest["identity"] == record["identity"] and manifest["buildId"] == record["buildId"]
                and manifest["component"]["bytes"] + manifest["common"]["bytes"] +
                (root/"BUNDLE.json").stat().st_size == record["installedBytes"], "wrong installation size or build")
    require(not os.path.lexists(installed) and installed.resolve() == installed
            and sha(product) == record["archiveSha256"], "installer or prefix changed")
    mac.run("/usr/bin/sudo", "-n", "/usr/sbin/installer", "-pkg", product, "-target", "/", private=True)
    receipt = plistlib.loads(subprocess.check_output(["/usr/sbin/pkgutil", "--pkg-info-plist", meta["identifier"]]))
    require(receipt["pkg-version"] == meta["version"] and receipt["volume"] == "/" and
            receipt["install-location"].strip("/") == meta["location"].lstrip("/"), "wrong registered product")
    require(installed.resolve(strict=True) == installed and nb.validate(installed) == manifest
            and sha(installed/"BUNDLE.json") == record["manifestSha256"], "installed files changed")
    verify_images(installed, manifest, host, team)
    # Check first use in the installed tree before copying the whole tree for relocation.
    launch(installed, work, manifest)
    root = work/"installed copy"
    subprocess.run(["/bin/cp", "-cR", installed, root], check=True)
    require(nb.validate(root) == manifest, "relocated product changed")
    return root, installation_record(record)


def installation_record(record):
    meta = header(record["host"])
    return dict(identifier=meta["identifier"], location=meta["location"], version=meta["version"],
                stapledSha256=record["archiveSha256"], manifestSha256=record["manifestSha256"],
                teamSha256=record["apple"]["teamSha256"], images=list(IMAGES), stapler="verified",
                gatekeeper="verified", parity="1", bell="11", registered=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("preview",))
    parser.add_argument("--host", choices=TARGET, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--record-sha256", required=True)
    parser.add_argument("--archive-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    os.umask(0o077)
    try:
        result = prepare(args)
    except (OSError, KeyError, TypeError, ValueError, subprocess.CalledProcessError, ElementTree.ParseError, tarfile.TarError) as exc:
        parser.error(str(exc))
    print(json.dumps({k: result[k] for k in ("stage", "target", "revision", "nativeCapabilities",
                                            "developerID", "releaseEligible")}, sort_keys=True))


if __name__ == "__main__":
    main()
