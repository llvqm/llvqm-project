"""Independent target checks and whole-file differences for standalone applications."""
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import struct
import subprocess
import sys
import tempfile
import unittest

spec = importlib.util.spec_from_file_location("host_image", Path(__file__).resolve().parents[1]/"ci/host_image.py")
image = importlib.util.module_from_spec(spec)
spec.loader.exec_module(image)


def macho(lib=b"/usr/lib/libSystem.B.dylib", uuid=1, sig=b"abc"):
    def command(tag, fields):
        n = (len(fields)+15) & ~7
        return struct.pack("<II", tag, n) + fields.ljust(n-8, b"\0")

    commands = (command(0x32, struct.pack("<4I", 1, 15 << 16, 0, 0))
                + command(0xe, struct.pack("<I", 12) + b"/usr/lib/dyld\0")
                + command(0xc, struct.pack("<4I", 24, 0, 0, 0) + lib + b"\0")
                + command(0x1b, struct.pack("<QQ", uuid, 0)))
    commands += command(0x1d, struct.pack("<II", 32+len(commands)+16, len(sig)))
    return struct.pack("<8I", 0xfeedfacf, 0x100000c, 0, 2, 5, len(commands), 0, 0) + commands + sig


def elf(lib=b"libc.so.6", build_id=b"abcd"):
    """ELF64 tables without section headers, with nonzero virtual base."""
    data = bytearray(1024)
    base = 0x400000
    struct.pack_into("<16sHHIQQQ IHHH", data, 0, b"\x7fELF\2\1\1", 2, 62, 1, base+900, 64, 0, 0, 64, 56, 4)
    interp = b"/lib64/ld-linux-x86-64.so.2\0"
    data[320:320+len(interp)] = interp
    strings = lib + b"\0GLIBC_2.9\0GLIBC_2.34\0"
    data[544:544+len(strings)] = strings
    for i, (tag, offset, size) in enumerate([(1, 0, len(data)), (3, 320, len(interp)), (2, 384, 96), (4, 768, 20)]):
        struct.pack_into("<II6Q", data, 64+i*56, tag, 5, offset, base+offset, 0, size, size, 4)
    for i, (tag, value) in enumerate([(1, 0), (5, base+544), (10, len(strings)),
                                      (0x6ffffffe, base+640), (0x6fffffff, 1)]):
        struct.pack_into("<QQ", data, 384+16*i, tag, value)
    struct.pack_into("<HHIII", data, 640, 1, 2, 0, 16, 0)
    struct.pack_into("<II", data, 664, strings.index(b"GLIBC_2.9"), 16)
    struct.pack_into("<II", data, 680, strings.index(b"GLIBC_2.34"), 0)
    struct.pack_into("<III4s4s", data, 768, 4, 4, 3, b"GNU\0", build_id)
    return data


class Inspection(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.left, self.right = Path(tmp.name)/"first", Path(tmp.name)/"other directory"

    def test_linux_version_requirements(self):
        self.left.write_bytes(elf() + b"GLIBC_99.9\0libunrelated.so\0")
        self.assertEqual(image.inspect(self.left), dict(
            os="linux", cpu="x86_64", minimum=None, glibc="2.34",
            shared=["libc.so.6"], interpreter="/lib64/ld-linux-x86-64.so.2"))

    def test_macos_identity_and_metadata_offsets(self):
        self.left.write_bytes(macho())
        self.right.write_bytes(macho(uuid=2, sig=b"AxC"))
        self.assertEqual(image.inspect(self.left), image.inspect(self.right))
        self.assertEqual(image.inspect(self.left), dict(
            os="macos", cpu="arm64", minimum="15.0", glibc=None,
            shared=["/usr/lib/libSystem.B.dylib"], interpreter="/usr/lib/dyld"))
        report = image.compare(self.left, self.right)
        self.assertFalse(report["identical"])
        self.assertEqual(report["changedBytes"], 4)
        uuid, sig = report["regions"]
        self.assertEqual((uuid["kind"], uuid["changedBytes"]), ("LC_UUID", 1))
        self.assertEqual(sig, dict(kind="LC_CODE_SIGNATURE", changedBytes=3,
                                   firstOffset=len(macho())-3, lastOffset=len(macho())-1))

    def test_build_id_other_bytes_and_size(self):
        self.left.write_bytes(elf() + b"X")
        self.right.write_bytes(elf(build_id=b"bbcd") + b"Y extra")
        self.assertEqual(image.inspect(self.left), image.inspect(self.right))
        report = image.compare(self.left, self.right)
        self.assertEqual(report["changedBytes"], 8)
        self.assertEqual((report["leftBytes"], report["rightBytes"]), (1025, 1031))
        self.assertEqual([(r["kind"], r["firstOffset"], r["lastOffset"]) for r in report["regions"]],
                         [("NT_GNU_BUILD_ID", 784, 784), ("unattributed", 1024, 1024), ("right-only", 1025, 1030)])
        self.assertEqual(image.compare(self.right, self.left)["regions"][-1]["kind"], "left-only")

    def test_invalid_and_non_system_inputs(self):
        for data in (b"", b"\x7fELF", elf()[:100], macho()[:-1], b"\xcf\xfa\xed\xfe",
                     elf(b"libleanshared.so"), macho(b"@rpath/libprivate.dylib"),
                     macho(b"/usr/lib/../../opt/libprivate.dylib")):
            self.left.write_bytes(data)
            with self.assertRaises(ValueError):
                image.inspect(self.left)


class Native(unittest.TestCase):
    def test_against_platform_tools(self):
        with tempfile.TemporaryDirectory() as tmp:
            app = Path(tmp)/"sample image"
            subprocess.run(["cc", "-x", "c", "-", "-o", app], input=b"int main(void) {return 1;}\n", check=True)
            record = image.inspect(app)
            self.assertNotIn(tmp, json.dumps(record))
            self.assertEqual(record["cpu"], {"aarch64": "arm64"}.get(platform.machine(), platform.machine()))
            self.assertEqual(image.compare(app, app), dict(
                identical=True, leftBytes=app.stat().st_size, rightBytes=app.stat().st_size,
                changedBytes=0, regions=[]))
            if sys.platform == "darwin":
                load = subprocess.check_output(["otool", "-l", app], text=True)
                self.assertEqual(record["minimum"], re.search(r"^\s*minos ([\d.]+)", load, re.M)[1])
                libs = subprocess.check_output(["otool", "-L", app], text=True).splitlines()[1:]
                self.assertEqual(record["shared"], sorted(line.strip().split(" (")[0] for line in libs))
            else:
                output = subprocess.check_output(["readelf", "-W", "-d", "-V", app], text=True,
                                                 env={**os.environ, "LC_ALL": "C"})
                self.assertEqual(record["shared"], sorted(re.findall(r"Shared library: \[([^\]]+)\]", output)))
                versions = re.findall(r"Name: GLIBC_([\d.]+)", output)
                self.assertEqual(record["glibc"], max(versions, key=lambda v: tuple(map(int, v.split(".")))))
