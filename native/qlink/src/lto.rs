//! Verify the target linker's full-LTO product, even when nothing is retained.
use crate::image;
use crate::plan::{Input, Plan, Request};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Serialize)]
struct Artifact<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    module: Option<&'a str>,
    file: &'a str,
    sha256: String,
}

#[derive(Serialize)]
struct Record<'a> {
    schema: &'static str,
    mode: &'static str,
    os: &'a str,
    cpu: &'a str,
    inputs: Vec<Artifact<'a>>,
    output: Artifact<'a>,
}

// Apple ld writes a file. ld64.lld writes a directory containing one
// *.lto.o for full LTO. Do not follow a link in either position.
fn product(path: &Path) -> Result<PathBuf> {
    let meta =
        fs::symlink_metadata(path).context("target linker did not produce a full LTO object")?;
    if meta.is_file() {
        return Ok(path.to_owned());
    }
    ensure!(meta.is_dir(), "invalid full LTO output");
    let mut entries = fs::read_dir(path)?;
    let entry = entries.next().context("missing full LTO object")??;
    ensure!(
        entries.next().is_none()
            && entry.file_type()?.is_file()
            && entry.file_name().to_string_lossy().ends_with(".lto.o"),
        "expected one full LTO object from the target linker"
    );
    Ok(entry.path())
}

fn digest(data: &[u8]) -> String {
    let mut hex = String::with_capacity(64);
    for byte in Sha256::digest(data) {
        write!(&mut hex, "{byte:02x}").unwrap();
    }
    hex
}

pub fn verify(r: &Request, plan: &Plan) -> Result<()> {
    let path = Path::new("out/host-lto.o");
    let obj = product(path)?;
    let data = fs::read(&obj)?;
    image::verify_object(&data, &r.target)?;
    let mut inputs = Vec::new();
    for (i, module) in plan.modules.iter().enumerate() {
        let name = match &r.input {
            Input::Qir { .. } => plan.sources[i].trim_start_matches("in/"),
            Input::Control { units, .. } => &units[i],
        };
        let bytes = fs::read(module)?;
        ensure!(
            bytes.starts_with(b"BC\xc0\xde") || bytes.starts_with(b"\xde\xc0\x17\x0b"),
            "expected LLVM bitcode for {name}"
        );
        if r.save_temps {
            inputs.push(Artifact {
                module: Some(name),
                file: module.trim_start_matches("out/"),
                sha256: digest(&bytes),
            });
        }
    }
    if obj != path {
        fs::remove_file(&obj)?;
        fs::remove_dir(path)?;
        if r.save_temps {
            fs::write(path, &data)?;
        }
    } else if !r.save_temps {
        fs::remove_file(path)?;
    }
    if r.save_temps {
        let record = Record {
            schema: "llvqm.host-lto/1",
            mode: "full",
            os: &r.target.os,
            cpu: &r.target.cpu,
            inputs,
            output: Artifact {
                module: None,
                file: "host-lto.o",
                sha256: digest(&data),
            },
        };
        let mut json = serde_json::to_vec_pretty(&record)?;
        json.push(b'\n');
        fs::write("out/host-lto.json", json)?;
    }
    Ok(())
}
