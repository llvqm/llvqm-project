//! Check the native image without loading it or looking up symbols.
use crate::plan::{Input, Target};
use anyhow::{Context, Result, bail, ensure};
use object::read::macho::LoadCommandVariant;
use object::{
    Architecture, File, Object, ObjectKind, ObjectSection, ObjectSegment, SectionFlags, elf, macho,
};
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashSet};

const MAGIC: &[u8] = b"\0\xffLLVQM.exe/1\r\n\x1a\n";

pub struct Index {
    target: Target,
    payload: serde_json::Value,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Metadata {
    schema: String,
    target: Target,
    abi: Abi,
    entry: String,
    hosts: Vec<Host>,
    optimization: Optimization,
    static_instructions: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Abi {
    schema: String,
    llvqm: String,
    runtime: String,
    lean: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Host {
    module: Vec<String>,
    name: String,
    out: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Optimization {
    level: Option<String>,
    passes: Option<Vec<String>>,
    #[serde(default)]
    overrides: BTreeMap<String, bool>,
    tune: String,
    #[serde(rename = "lto")]
    _logical_lto: bool,
    host_lto: bool,
}

pub fn expected(bytes: &[u8], target: &Target, input: &Input, host_lto: bool) -> Result<Index> {
    let index: Metadata = serde_json::from_slice(bytes).context("invalid in/index.json")?;
    ensure!(
        index.schema == "llvqm.executable/1"
            && !index.entry.is_empty()
            && index.static_instructions > 0,
        "invalid LLVQM executable index"
    );
    ensure!(&index.target == target, "executable target mismatch");
    ensure!(
        index.abi.schema == "llvqm.abi/1" && !index.abi.llvqm.is_empty(),
        "invalid executable ABI"
    );
    match input {
        Input::Qir { .. } => ensure!(
            index.abi.runtime == "qir/1" && index.abi.lean.is_none() && index.hosts.is_empty(),
            "invalid QIR executable ABI or host references"
        ),
        Input::Control { portable, .. } => {
            ensure!(
                index.abi.runtime == "control/2"
                    && index.abi.lean.as_deref()
                        == Some(include_str!("../../../lean-toolchain").trim()),
                "invalid control executable ABI or Lean toolchain"
            );
            // Different call sites may use the same callback. SSA outputs
            // identify the calls, even after reordering the blocks.
            let mut seen = HashSet::new();
            ensure!(
                *portable == index.hosts.is_empty()
                    && index.hosts.iter().all(|host| {
                        !host.module.is_empty()
                            && host.module.iter().all(|s| !s.is_empty())
                            && !host.name.is_empty()
                            && !host.out.is_empty()
                            && seen.insert(&host.out)
                    }),
                "invalid control host references"
            );
        }
    }
    let opt = &index.optimization;
    let valid = match (opt.level.as_deref(), &opt.passes) {
        (Some("-O0" | "-O1" | "-O2" | "-O3" | "-Og" | "-Os" | "-Oz"), None) => {
            opt.overrides.keys().all(|key| !key.is_empty())
        }
        (None, Some(passes)) => opt.overrides.is_empty() && passes.iter().all(|p| !p.is_empty()),
        _ => false,
    };
    ensure!(
        valid && opt.host_lto == host_lto && !opt.tune.is_empty(),
        "invalid executable optimization settings"
    );
    // Keep the complete JSON for equality, including absent vs null fields.
    let payload: serde_json::Value = serde_json::from_slice(bytes)?;
    ensure!(
        payload["target"] == serde_json::to_value(target)?,
        "invalid index target"
    );
    Ok(Index {
        target: index.target,
        payload,
    })
}

fn check_cpu(file: &File<'_>, target: &Target) -> Result<()> {
    let cpu = match file.architecture() {
        Architecture::Aarch64 => "arm64",
        Architecture::X86_64 => "x86_64",
        _ => bail!("unsupported architecture"),
    };
    ensure!(
        file.is_little_endian() && cpu == target.cpu,
        "target CPU mismatch"
    );
    Ok(())
}

pub fn verify_object(bytes: &[u8], target: &Target) -> Result<()> {
    let file = File::parse(bytes).context("expected a native object after full LTO")?;
    ensure!(
        file.kind() == ObjectKind::Relocatable
            && matches!(
                (&file, target.os.as_str()),
                (File::Elf64(_), "linux") | (File::MachO64(_), "macos")
            ),
        "expected a {} {} native object after full LTO",
        target.os,
        target.cpu
    );
    check_cpu(&file, target)?;
    ensure!(
        file.sections()
            .any(|s| s.kind() == object::SectionKind::Text
                && s.data().is_ok_and(|data| !data.is_empty())),
        "full LTO object contains no machine code"
    );
    Ok(())
}

fn section<'a>(bytes: &'a [u8], target: &Target) -> Result<&'a [u8]> {
    let file = File::parse(bytes)?;
    check_cpu(&file, target)?;
    let name = match &file {
        File::Elf64(_) if target.os == "linux" => {
            ensure!(
                matches!(file.kind(), ObjectKind::Executable | ObjectKind::Dynamic),
                "expected ELF executable"
            );
            ".llvqm"
        }
        File::MachO64(mach) if target.os == "macos" => {
            ensure!(
                file.kind() == ObjectKind::Executable,
                "expected Mach-O executable"
            );
            let endian = mach.endian();
            let mut commands = mach.macho_load_commands()?;
            let mut minimum = None;
            while let Some(cmd) = commands.next()? {
                let version = match cmd.variant()? {
                    LoadCommandVariant::BuildVersion(v, _) => {
                        ensure!(
                            v.platform.get(endian) == macho::PLATFORM_MACOS,
                            "expected macOS platform"
                        );
                        v.minos.get(endian)
                    }
                    LoadCommandVariant::VersionMin(v)
                        if cmd.cmd() == macho::LC_VERSION_MIN_MACOSX =>
                    {
                        v.version.get(endian)
                    }
                    _ => continue,
                };
                ensure!(minimum.is_none(), "duplicate deployment target");
                minimum = Some(format!("{}.{}", version.major(), version.minor()));
            }
            ensure!(
                minimum == target.minimum,
                "Mach-O deployment target mismatch"
            );
            "__llvqm"
        }
        _ => bail!("executable format does not match the target"),
    };
    let mut found = None;
    for s in file.sections() {
        if s.name_bytes()? != name.as_bytes() {
            continue;
        }
        ensure!(found.is_none(), "duplicate LLVQM executable index section");
        match s.flags() {
            SectionFlags::Elf { sh_type, sh_flags } => ensure!(
                sh_type == elf::SHT_PROGBITS
                    && sh_flags.contains(elf::SHF_ALLOC)
                    && !sh_flags.contains(elf::SHF_WRITE),
                "expected read-only ELF index"
            ),
            SectionFlags::MachO { .. } => {
                ensure!(s.segment_name()? == Some("__TEXT"), "expected __TEXT index")
            }
            _ => bail!("unexpected index section"),
        }
        // The section must also correspond to actual read-only mapped bytes.
        let data = s.data()?;
        let mut mapped = false;
        for seg in file.segments() {
            if let Some(range) = seg.data_range(s.address(), s.size())? {
                ensure!(
                    seg.permissions().readonly() && std::ptr::eq(range, data),
                    "invalid index mapping"
                );
                mapped = true;
            }
        }
        ensure!(mapped, "unmapped LLVQM executable index");
        found = Some(data);
    }
    found.context("missing LLVQM executable index section")
}

fn decode(section: &[u8]) -> Result<&[u8]> {
    let body = section
        .strip_prefix(MAGIC)
        .context("invalid LLVQM index magic")?;
    let (len, rest) = body
        .split_first_chunk::<4>()
        .context("truncated index length")?;
    let (digest, json) = rest
        .split_first_chunk::<32>()
        .context("truncated index digest")?;
    ensure!(
        u32::from_le_bytes(*len) as usize == json.len(),
        "invalid executable index length"
    );
    ensure!(
        Sha256::digest(json)[..] == digest[..],
        "executable index checksum mismatch"
    );
    Ok(json)
}

pub fn verify(bytes: &[u8], expected: &Index) -> Result<()> {
    let actual = decode(section(bytes, &expected.target)?)?;
    // The C declaration stores executable.encode's sorted compact JSON.
    // Checking those bytes also rejects duplicate fields in the image.
    ensure!(
        actual == serde_json::to_vec(&expected.payload)?,
        "linked executable index disagrees with the selected program"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    #[test]
    fn index_requires_complete_header_and_digest() {
        let payload = b"{}";
        let mut bytes = MAGIC.to_vec();
        bytes.extend((payload.len() as u32).to_le_bytes());
        bytes.extend(Sha256::digest(payload));
        bytes.extend(payload);
        assert_eq!(decode(&bytes).unwrap(), payload);
        for n in 0..bytes.len() {
            assert!(decode(&bytes[..n]).is_err());
        }
        bytes[MAGIC.len() + 4] ^= 1;
        assert!(decode(&bytes).unwrap_err().to_string().contains("checksum"));
    }

    #[test]
    fn expected_index_must_match_qir_link() {
        let target = Target {
            os: "linux".into(),
            cpu: "x86_64".into(),
            minimum: None,
        };
        let doc = json!({
            "schema":"llvqm.executable/1", "entry":"outputPair", "target":target,
            "hosts":[], "staticInstructions":7,
            "abi":{"llvqm":"0.1.3","runtime":"qir/1","schema":"llvqm.abi/1"},
            "optimization":{"level":"-O0","tune":"generic","lto":false,"hostLto":false}
        });
        let input = serde_json::from_value(json!({"kind":"qir/1","parts":2})).unwrap();
        let check = |v: &Value| expected(&serde_json::to_vec(v).unwrap(), &target, &input, false);
        assert!(check(&doc).is_ok());
        for (key, value) in [
            ("/target/cpu", json!("arm64")),
            ("/hosts", json!([{}])),
            ("/abi/runtime", json!("control/2")),
            ("/optimization/hostLto", json!(true)),
            ("/staticInstructions", json!(0)),
        ] {
            let mut invalid = doc.clone();
            *invalid.pointer_mut(key).unwrap() = value;
            assert!(check(&invalid).is_err(), "{key}");
        }
    }

    #[test]
    fn control_checks_lean_and_distinguishes_calls_by_output() {
        let target = Target {
            os: "linux".into(),
            cpu: "x86_64".into(),
            minimum: None,
        };
        let mut doc = json!({
            "schema":"llvqm.executable/1", "entry":"firstHit", "target":target,
            "hosts":[], "staticInstructions":7,
            "abi":{"llvqm":"0.1.3","runtime":"control/2","schema":"llvqm.abi/1",
                   "lean":include_str!("../../../lean-toolchain").trim()},
            "optimization":{"level":"-Og","tune":"generic","lto":false,"hostLto":false}
        });
        let check = |v: &Value, portable| {
            let input = Input::Control {
                portable,
                units: vec![],
            };
            expected(&serde_json::to_vec(v).unwrap(), &target, &input, false)
        };
        assert!(check(&doc, true).is_ok());
        assert!(check(&doc, false).is_err());
        let host = json!({"module":["Decide"],"name":"decideHit","out":"v6"});
        doc["hosts"] = json!([host, host]);
        assert!(check(&doc, false).is_err());
        doc["hosts"][1]["out"] = json!("v7");
        assert!(check(&doc, false).is_ok());
        assert!(check(&doc, true).is_err());
        doc["abi"]["lean"] = json!("other");
        assert!(check(&doc, false).is_err());
    }
}
