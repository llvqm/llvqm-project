"""Portable installer tests. No Apple service, signing identity or admin access."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT/"ci"), *sys.path]):
    import macos_distribution as product
    import macos_notary as notary

nb = product.nb
ARM, INTEL = "macos-arm64", "macos-x86_64"


class Product(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.meta = product.header(ARM)
        self.component = self.root/"LLVQM.pkg"
        self.payload = self.component/"Payload"
        self.payload.mkdir(parents=True)
        (self.component/"Bom").touch()
        self.distribution = self.root/"Distribution"
        self.distribution.write_text(
            '<installer-gui-script><options customize="never" require-scripts="false" hostArchitectures="arm64"/>'
            '<volume-check><allowed-os-versions><os-version min="15.0"/></allowed-os-versions></volume-check>'
            '<pkg-ref id="{identifier}" version="{version}">#LLVQM.pkg</pkg-ref></installer-gui-script>'.format(
                **self.meta))
        (self.component/"PackageInfo").write_text(
            '<pkg-info identifier="{identifier}" version="{version}" install-location="{location}"/>'.format(
                **self.meta))

    def test_only_one_local_component_on_the_expected_mac(self):
        self.assertEqual(product.product_payload(self.root, self.meta), self.payload)
        for meta in [product.header(INTEL), product.header(ARM, preview=True), dict(self.meta, minimum="14.0"),
                     dict(self.meta, location="/Applications"), dict(self.meta, version="999.0")]:
            with self.assertRaises(ValueError):
                product.product_payload(self.root, meta)
        text = self.distribution.read_text()
        for old, new in [("#LLVQM.pkg", "#../Other.pkg"), ("</volume-check>", "</volume-check><script/>"),
                         ("arm64", "arm64,x86_64"), ("</installer-gui-script>",
                         "<pkg-ref>#other.pkg</pkg-ref></installer-gui-script>")]:
            self.distribution.write_text(text.replace(old, new))
            with self.assertRaises(ValueError):
                product.product_payload(self.root, self.meta)
        self.distribution.write_text(text)
        (self.component/"Scripts").mkdir()
        with self.assertRaises(ValueError):
            product.product_payload(self.root, self.meta)

    def test_install_modes_and_ownership(self):
        manifest = dict(component=dict(files={"cli": dict(mode=0o755)}),
                        common=dict(files={"LICENSE": dict(mode=0o644)}))
        listing = (".\t40755\t0\t0\n./cli\t100755\t0\t0\n./lean\t40755\t0\t0\n"
                   "./lean/LICENSE\t100644\t0\t0\n./BUNDLE.json\t100644\t0\t0")
        (self.payload/"lean").mkdir()
        self.payload.chmod(0o755)
        (self.payload/"lean").chmod(0o755)
        product.verify_bom(self.payload, manifest, listing)
        for wrong in (listing.replace("40755", "40700"), listing.replace("100644", "100755"),
                      listing.replace("\t0\t0", "\t1\t1"), listing + "\n" + listing):
            with self.assertRaises(ValueError):
                product.verify_bom(self.payload, manifest, wrong)
        (self.payload/"lean").chmod(0o700)
        with self.assertRaisesRegex(ValueError, "inaccessible"):
            product.verify_bom(self.payload, manifest, listing)

    def fixture(self):
        for name in [*product.IMAGES, *("bin/"+n for n in nb.LAUNCHERS), "NOTICE"]:
            p = self.payload/name
            p.parent.mkdir(exist_ok=True, parents=True)
            p.write_bytes(b"unsigned")
            p.chmod(0o644 if name == "NOTICE" else 0o755)
        return dict(identity=dict(platform=ARM), capabilities={}, images={n: dict(cpu="arm64") for n in product.IMAGES},
                    component=nb.table(nb.tree(self.payload, component=True), "."),
                    common=nb.table(nb.tree(self.payload/"lean"), "lean"))

    def test_verifier_is_compiled_after_signing_and_signed_last(self):
        data = self.fixture()
        events = []

        def sign(path):
            events.append(path.relative_to(self.payload).as_posix())
            path.write_bytes(path.read_bytes()+b" signature")

        def compile_verifier(src, root, identity, build, env):
            self.assertEqual(events, list(product.LIBRARIES+product.TOOLS))
            core = nb.tree(root, component=True)
            del core[nb.CHECKER]
            self.assertEqual(identity["payloadSha256"], nb.inventory_hash(core))
            self.assertEqual(identity["sharedSha256"], nb.inventory_hash(nb.tree(root/"lean")))
            self.assertEqual(build, nb.package.sha(nb.canonical(identity)))
            (root/nb.CHECKER).write_bytes(build.encode())

        with patch.object(nb, "compile_inventory", side_effect=compile_verifier), \
                patch.object(nb, "dynamic_images", return_value=data["images"]):
            signed = product.reseal(self.payload, data, sign)
        self.assertEqual(events, list(product.IMAGES))
        self.assertEqual(nb.tree(self.payload, component=True), signed["component"]["files"])
        self.assertEqual(product.capabilities(signed)["installation"], signed["identity"])
        self.assertEqual(signed["identity"]["executableSha256"], nb.sha(self.payload/"bin/llvqm"))

    def test_refuse_extra_code_or_modified_resources(self):
        original = self.fixture()
        with self.assertRaisesRegex(ValueError, "native image inventory"):
            product.verify_images(self.payload, dict(original, images={}), ARM)
        with self.assertRaisesRegex(ValueError, "wrong Mac CPU"):
            product.verify_images(self.payload, original, INTEL)
        with self.assertRaisesRegex(ValueError, "unexpected executable"):
            entries = dict(original["component"]["files"], unexpected=dict(mode=0o755))
            product.verify_images(self.payload, dict(original, component=dict(files=entries)), ARM)

        def sign(path):
            path.write_bytes(b"changed")
            (self.payload/"NOTICE").write_bytes(b"bad")

        with patch.object(nb, "compile_inventory"), self.assertRaisesRegex(ValueError, "signed file set"):
            product.reseal(self.payload, original, sign)

    def test_no_automatic_signing(self):
        with patch.object(product.platform, "system", return_value="Darwin"), \
                patch.dict(product.os.environ, dict(CI="true")), patch.object(product, "approved_input") as check, \
                self.assertRaisesRegex(ValueError, "protected native"):
            product.prepare(SimpleNamespace(action="sign", host=ARM, revision="a"*40))
        check.assert_not_called()

    def test_rehearsal_does_not_authorize_distribution(self):
        data = dict(schema=product.mac.SCHEMA, revision="e"*40, target=product.TARGET[ARM], developerID="verified",
                    installation="pending", notarization="pending", signedSha256="c"*64, releaseEligible=False)
        path = self.root/"signing.json"
        nb.save(path, data)
        args = SimpleNamespace(input=self.root, revision=data["revision"], target=data["target"], distribution=True,
                               signing_sha256=nb.sha(path), signed_sha256=data["signedSha256"])
        with self.assertRaisesRegex(ValueError, "package type"):
            notary.reviewed_record(args)

    def test_only_public_metadata_goes_into_the_test_payload(self):
        src = self.root/"src"
        src.mkdir()
        (src/nb.package.NAME).write_bytes(b"source")
        (src/"capabilities.json").write_bytes(b"cli")
        final = self.payload/product.name(ARM)
        final.write_bytes(b"stapled")
        record = dict(identity=dict(sourceSha256=nb.sha(src/nb.package.NAME)), releaseEligible=False,
                      capabilitiesSha256=nb.sha(src/"capabilities.json"))
        info = dict(record=record, package=self.meta, teamSha256="e"*64, signedSha256="a"*64, inputRecordSha256="c"*64,
                    inputArchiveSha256="d"*64)
        receipt = dict(stapledSha256=nb.sha(final), notarization="Accepted", stapler="verified", signingSha256="1"*64,
                       gatekeeper="verified", notaryLogSha256="b"*64, submissionId="private")
        product.final_payload(info, src, final, receipt)
        output = self.payload/"record.json"
        self.assertNotIn("private", output.read_text())
        result = json.loads(output.read_bytes())
        self.assertEqual(result["archiveSha256"], nb.sha(final))
        self.assertNotEqual(result["archiveSha256"], result["apple"]["submittedSha256"])
        self.assertFalse(result["releaseEligible"])
        self.assertEqual(set(p.name for p in self.payload.iterdir()),
                         {final.name, "record.json", nb.package.NAME, "capabilities.json"})
