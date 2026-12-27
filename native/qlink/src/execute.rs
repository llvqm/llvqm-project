use crate::Failure;
use crate::plan::{Job, Plan, Request};
use crate::{image, lto};
use anyhow::{Context, Result, ensure};
use std::fs::{self, File};
use std::process::Command;
use std::thread;

fn check_file(path: &str) -> Result<()> {
    let meta = fs::symlink_metadata(path).with_context(|| format!("cannot read {path}"))?;
    ensure!(
        meta.is_file() && meta.len() > 0,
        "expected a nonempty regular file at {path}"
    );
    Ok(())
}

fn preflight(r: &Request, plan: &Plan) -> Result<image::Index> {
    ensure!(
        fs::symlink_metadata("in")?.is_dir(),
        "expected input directory in/"
    );
    for path in plan.sources.iter().chain(&plan.libraries) {
        check_file(path)?;
    }
    check_file("in/index.json")?;
    // All the required names exist. Reject any additional (stale) units.
    ensure!(
        fs::read_dir("in")?.count() == plan.sources.len() + 1,
        "unexpected files in in/"
    );
    let index = image::expected(&fs::read("in/index.json")?, &r.target, &r.input, r.host_lto)?;
    // Never take ownership of a directory supplied by the caller.
    fs::create_dir("out").context("expected a fresh output directory")?;
    Ok(index)
}

fn run(job: &Job, number: usize, minimum: Option<&str>) -> Result<(), Failure> {
    let mut error = Failure::new(job.phase, "");
    error.job = Some(number);
    let mut invoke = || -> Result<()> {
        let mut cmd = Command::new(&job.argv[0]);
        cmd.args(&job.argv[1..]);
        if let Some(minimum) = minimum {
            cmd.env("MACOSX_DEPLOYMENT_TARGET", minimum);
        }
        if let Some(source) = &job.stdin {
            cmd.stdin(File::open(source)?);
        }
        let result = cmd
            .output()
            .with_context(|| format!("cannot start {}", job.argv[0]))?;
        if !result.status.success() {
            error.tool_status = result.status.code();
            let msg = [result.stderr, result.stdout].concat();
            anyhow::bail!(
                "{} failed ({}): {}",
                job.argv[0],
                result.status,
                String::from_utf8_lossy(&msg).trim()
            );
        }
        if let Some(output) = &job.output {
            check_file(output)?;
        }
        Ok(())
    };
    invoke().map_err(|e| {
        error.diagnostic = format!("{e:#}");
        error
    })
}

fn jobs(plan: &Plan, started: &mut usize, minimum: Option<&str>) -> Result<(), Failure> {
    let (parallel, serial) = plan.jobs.split_at(plan.modules.len());
    for batch in parallel.chunks(4) {
        thread::scope(|scope| {
            let mut handles = Vec::new();
            for job in batch {
                let number = *started;
                handles.push(
                    thread::Builder::new()
                        .spawn_scoped(scope, move || run(job, number, minimum))
                        .map_err(|e| Failure::new("compile", e))?,
                );
                *started += 1;
            }
            // The scope also joins the remaining workers if one fails.
            for handle in handles {
                handle
                    .join()
                    .map_err(|_| Failure::new("compile", "worker panicked"))??;
            }
            Ok(())
        })?;
    }
    for job in serial {
        *started += 1;
        run(job, *started - 1, minimum)?;
    }
    Ok(())
}

fn finish(plan: &Plan, expected: &image::Index) -> Result<()> {
    image::verify(&fs::read("out/program")?, expected)?;
    if plan.artifacts.is_empty() {
        for job in &plan.jobs[..plan.jobs.len() - 1] {
            if let Some(output) = &job.output {
                fs::remove_file(output)?;
            }
        }
    } else if plan.artifacts.iter().any(|name| name == "linked.ll") {
        // Match qlink._host's path-independent saved IR.
        let path = "out/linked.ll";
        let ir = fs::read(path)?;
        if ir.starts_with(b"; ModuleID = ") {
            let pos = ir
                .iter()
                .position(|b| *b == b'\n')
                .context("invalid LLVM IR header")?;
            fs::write(path, &ir[pos + 1..])?;
        }
    }
    ensure!(
        fs::read_dir("out")?.count() == plan.artifacts.len() + 1,
        "unexpected linker output"
    );
    Ok(())
}

pub fn build(r: &Request, plan: &Plan, started: &mut usize) -> Result<(), Failure> {
    let expected = preflight(r, plan).map_err(|e| Failure::new("input", e))?;
    let result = jobs(plan, started, r.target.minimum.as_deref())
        .and_then(|()| {
            if r.host_lto {
                lto::verify(r, plan).map_err(|e| Failure::new("host-lto", e))?;
            }
            Ok(())
        })
        .and_then(|()| finish(plan, &expected).map_err(|e| Failure::new("image", e)));
    if result.is_err() {
        // Only the private scratch directory created by this invocation.
        let _ = fs::remove_dir_all("out");
    }
    result
}
