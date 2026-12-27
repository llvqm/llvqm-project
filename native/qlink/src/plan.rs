use anyhow::{Result, bail, ensure};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::num::NonZeroU16;
use std::path::Path;

#[derive(Deserialize, PartialEq)]
#[serde(rename_all = "lowercase")]
pub enum Action {
    Build,
    Preview,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Target {
    pub os: String,
    pub cpu: String,
    pub minimum: Option<String>,
}

impl Target {
    fn clang_flags(&self) -> Vec<String> {
        match &self.minimum {
            None => vec![],
            Some(min) => vec![
                "-arch".into(),
                self.cpu.clone(),
                format!("-mmacosx-version-min={min}"),
            ],
        }
    }
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields, rename_all_fields = "camelCase")]
enum Tools {
    Qir {
        clang: String,
        llvm_link: String,
        opt: String,
    },
    Control {
        leanc: String,
        runtime: String,
        minimal_init: Option<String>,
    },
    Sdk {
        xcrun: String,
        sdk: String,
        runtime: String,
        archives: Vec<String>,
    },
}

#[derive(Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
pub enum Input {
    #[serde(rename = "qir/1")]
    Qir { parts: NonZeroU16 },
    #[serde(rename = "control/2")]
    Control { portable: bool, units: Vec<String> },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct Request {
    schema: String,
    pub action: Action,
    pub target: Target,
    pub input: Input,
    pub host_lto: bool,
    lto_linker: Option<String>,
    pub save_temps: bool,
    #[serde(default)]
    pub verbose: bool,
    tools: Tools,
}

fn valid(s: &str) -> bool {
    !s.is_empty() && !s.contains('\0')
}

impl Request {
    fn path(&self, path: &str) -> bool {
        valid(path) && (self.action == Action::Preview || Path::new(path).is_absolute())
    }

    fn check_target(&self) -> Result<()> {
        let t = &self.target;
        ensure!(
            matches!(t.cpu.as_str(), "arm64" | "x86_64"),
            "unsupported target CPU"
        );
        match (t.os.as_str(), &t.minimum) {
            ("linux", None) => (),
            ("macos", Some(min)) => {
                let version = min
                    .split_once('.')
                    .and_then(|(x, y)| Some((x.parse::<u8>().ok()?, y.parse::<u8>().ok()?)));
                ensure!(
                    matches!(version, Some((x @ 1..=99, y @ 0..=99)) if *min == format!("{x}.{y}")),
                    "expected macOS minimum MAJOR.MINOR"
                );
            }
            _ => bail!("invalid target OS or deployment minimum"),
        }
        if self.action == Action::Build {
            let cpu = match std::env::consts::ARCH {
                "aarch64" => "arm64",
                arch => arch,
            };
            ensure!(
                t.os == std::env::consts::OS,
                "cross-OS links are not supported"
            );
            if t.cpu != cpu {
                ensure!(t.os == "macos", "cross-CPU links require macOS");
                ensure!(
                    !matches!(self.tools, Tools::Control { .. }),
                    "cross-CPU control links require a target Lean SDK"
                );
            }
        }
        Ok(())
    }

    pub fn plan(&self) -> Result<Plan> {
        ensure!(self.schema == "llvqm.link/1", "expected llvqm.link/1");
        self.check_target()?;
        if let Some(path) = &self.lto_linker {
            ensure!(
                self.host_lto && self.path(path),
                "expected a target linker path with host LTO"
            );
        }
        let mut plan = match &self.input {
            Input::Qir { parts } => {
                let Tools::Qir {
                    clang,
                    llvm_link,
                    opt,
                } = &self.tools
                else {
                    bail!("expected LLVM tools for QIR");
                };
                ensure!(
                    valid(clang) && valid(llvm_link) && valid(opt),
                    "expected LLVM tool paths"
                );
                qir(self, parts.get(), clang, llvm_link, opt)
            }
            Input::Control { portable, units } => {
                ensure!(
                    units.last().is_some_and(|s| s == "LLVQMHostMain"),
                    "missing final LLVQMHostMain unit"
                );
                ensure!(
                    *portable == (units.len() == 1),
                    "control units disagree with portability"
                );
                let mut seen = HashSet::new();
                ensure!(
                    units.iter().all(|name| valid(name) && seen.insert(name)),
                    "invalid or duplicate control unit"
                );
                self.control(units.len(), *portable)?
            }
        };
        if self.save_temps && self.host_lto {
            plan.artifacts
                .extend(["host-lto.o".into(), "host-lto.json".into()]);
        }
        Ok(plan)
    }

    fn control(&self, count: usize, portable: bool) -> Result<Plan> {
        let mut flags = Vec::new();
        let (compiler, libraries) = match &self.tools {
            Tools::Control {
                leanc,
                runtime,
                minimal_init,
            } => {
                ensure!(valid(leanc), "expected leanc path");
                ensure!(
                    portable || minimal_init.is_none(),
                    "callbacks require the full Lean initializer"
                );
                let libs: Vec<_> = std::iter::once(runtime)
                    .chain(minimal_init)
                    .cloned()
                    .collect();
                (vec![leanc.clone()], libs)
            }
            Tools::Sdk {
                xcrun,
                sdk,
                runtime,
                archives,
            } => {
                ensure!(
                    self.target.os == "macos" && valid(xcrun) && self.path(sdk),
                    "expected macOS target SDK"
                );
                // The SDK provider has already checked the Lean release and
                // archive slices. Only the host's xcrun ever runs here.
                let root = Path::new(sdk).join("lib");
                ensure!(
                    !archives.is_empty()
                        && archives.iter().all(|s| Path::new(s).starts_with(&root)),
                    "expected target SDK archives"
                );
                for (i, archive) in archives.iter().enumerate() {
                    if Path::new(archive).ends_with("libinitialize_minimal.a") {
                        ensure!(
                            portable && i == 0,
                            "invalid minimal initializer for target SDK"
                        );
                    }
                }
                let mut cc = vec![
                    xcrun.clone(),
                    "--sdk".into(),
                    "macosx".into(),
                    "clang".into(),
                ];
                cc.extend(self.target.clang_flags());
                cc.extend(["-ffp-contract=off", "-fvisibility=hidden", "-I"].map(String::from));
                cc.push(format!("{sdk}/include"));
                flags.extend(["-lc++".into(), "-Wl,-dead_strip".into()]);
                let libs = std::iter::once(runtime).chain(archives).cloned().collect();
                (cc, libs)
            }
            _ => bail!("expected Lean tools for control"),
        };
        ensure!(
            libraries.iter().all(|p| self.path(p)),
            "expected absolute runtime archive path"
        );
        if self.target.os == "macos" {
            flags.push("-Wl,-fatal_warnings".into());
        }
        let mut plan = Plan {
            libraries,
            ..Plan::default()
        };
        let mut link = compiler.clone();
        for i in 0..count {
            let src = format!("in/unit{i}.c");
            plan.sources.push(src.clone());
            let mut cc = compiler.clone();
            cc.push("-O2".into());
            if self.host_lto {
                cc.extend(
                    [
                        "-flto=full",
                        "-ffp-contract=off",
                        "-emit-llvm",
                        "-c",
                        "-x",
                        "c",
                        "-",
                    ]
                    .map(String::from),
                );
                plan.compile(cc, Some(src), format!("out/unit{i}.bc"));
            } else if count == 1 {
                link.extend(["-O2".into(), "-ffp-contract=off".into(), src]);
            } else {
                cc.extend(["-ffp-contract=off".into(), "-c".into(), src]);
                plan.compile(cc, None, format!("out/unit{i}.o"));
            }
        }
        let tail = plan.libraries.iter().cloned().chain(flags).collect();
        plan.link(self, link, tail);
        Ok(plan)
    }
}

#[derive(Serialize)]
pub struct Job {
    pub phase: &'static str,
    pub argv: Vec<String>,
    pub stdin: Option<String>,
    pub output: Option<String>,
}

#[derive(Default)]
pub struct Plan {
    pub jobs: Vec<Job>,
    pub sources: Vec<String>,
    pub libraries: Vec<String>,
    pub modules: Vec<String>,
    pub artifacts: Vec<String>,
}

impl Plan {
    // The first modules.len() jobs are independent. Everything after
    // them waits for the entire batch, regardless of completion order.
    fn compile(&mut self, mut argv: Vec<String>, stdin: Option<String>, output: String) {
        argv.extend(["-o".into(), output.clone()]);
        self.modules.push(output.clone());
        self.jobs.push(Job {
            phase: "compile",
            argv,
            stdin,
            output: Some(output),
        });
    }

    fn link(&mut self, r: &Request, mut argv: Vec<String>, tail: Vec<String>) {
        let qir = matches!(r.input, Input::Qir { .. });
        if r.save_temps && (qir || r.host_lto) {
            self.artifacts = self
                .jobs
                .iter()
                .filter_map(|job| job.output.as_deref())
                .map(|path| path.trim_start_matches("out/").into())
                .collect();
        }
        if r.host_lto {
            argv.extend(["-O2".into(), "-flto=full".into()]);
            let receipt = if r.target.os == "macos" {
                vec!["-object_path_lto", "out/host-lto.o"]
            } else {
                argv.push("-fuse-ld=lld".into());
                vec!["--lto-obj-path=out/host-lto.o"]
            };
            if let Some(path) = &r.lto_linker {
                argv.push(format!("--ld-path={path}"));
            }
            // Clang would recompile bare .bc arguments. Forward each
            // original module directly, including paths with commas.
            for arg in self.modules.iter().map(String::as_str).chain(receipt) {
                argv.extend(["-Xlinker".into(), arg.into()]);
            }
        } else if qir {
            argv.extend(["-O2".into(), "out/linked.bc".into()]);
        } else {
            argv.extend(self.modules.iter().cloned());
        }
        argv.extend(tail);
        argv.extend(["-o".into(), "out/program".into()]);
        self.jobs.push(Job {
            phase: "link",
            argv,
            stdin: None,
            output: Some("out/program".into()),
        });
    }
}

fn qir(r: &Request, parts: u16, clang: &str, llvm_link: &str, opt: &str) -> Plan {
    let mut cc = vec![clang.to_owned()];
    cc.extend(r.target.clang_flags());
    let mut plan = Plan::default();
    for i in 0..=parts {
        let (name, ext) = if i == 0 {
            ("host".into(), "c")
        } else {
            (format!("part{}", i - 1), "qir")
        };
        let src = format!("in/{name}.{ext}");
        let mut argv = cc.clone();
        let flags: &[&str] = match (r.host_lto, i == 0) {
            (true, true) => &[
                "-O2",
                "-flto=full",
                "-std=c11",
                "-x",
                "c",
                "-emit-llvm",
                "-c",
            ],
            (true, false) => &["-O2", "-flto=full", "-x", "ir", "-emit-llvm", "-c"],
            (false, true) => &["-std=c11", "-O2", "-emit-llvm", "-c", "-x", "c"],
            (false, false) => &["-x", "ir", "-emit-llvm", "-c"],
        };
        argv.extend(flags.iter().map(|s| s.to_string()));
        argv.push("-".into());
        plan.sources.push(src.clone());
        plan.compile(argv, Some(src), format!("out/{name}.bc"));
    }
    let linked = "out/linked.bc";
    let mut argv = vec![llvm_link.to_owned()];
    argv.extend(plan.modules.iter().cloned());
    argv.extend(["-o".into(), linked.into()]);
    plan.jobs.push(Job {
        phase: "llvm-link",
        argv,
        stdin: None,
        output: Some(linked.into()),
    });
    let mut argv = vec![opt.to_owned(), "-passes=verify".into()];
    if r.save_temps {
        argv.extend(["-S".into(), "-o".into(), "out/linked.ll".into()]);
    } else {
        argv.push("-disable-output".into());
    }
    argv.push(linked.into());
    plan.jobs.push(Job {
        phase: "verify",
        argv,
        stdin: None,
        output: r.save_temps.then(|| "out/linked.ll".into()),
    });
    if r.save_temps {
        let mut argv = cc.clone();
        argv.extend(["-O2", "-S", linked, "-o", "out/program.s"].map(String::from));
        plan.jobs.push(Job {
            phase: "assembly",
            argv,
            stdin: None,
            output: Some("out/program.s".into()),
        });
    }
    plan.link(r, cc, vec!["-lm".into()]);
    plan
}
