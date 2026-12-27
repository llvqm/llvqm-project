#![forbid(unsafe_code)]

mod execute;
mod image;
mod lto;
mod plan;

use std::io;
use std::process::ExitCode;

use plan::{Action, Request};
use serde::Serialize;
use serde_json::{Value, json};

const RESULT: &str = "llvqm.link-result/1";

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Failure {
    phase: &'static str,
    job: Option<usize>,
    tool_status: Option<i32>,
    diagnostic: String,
}

impl Failure {
    fn new(phase: &'static str, message: impl std::fmt::Display) -> Self {
        Self {
            phase,
            job: None,
            tool_status: None,
            diagnostic: format!("{message:#}"),
        }
    }

    fn response(self) -> Value {
        json!({"schema": RESULT, "status": "error", "error": self})
    }
}

fn run(request: Request) -> Value {
    let plan = match request.plan() {
        Ok(plan) => plan,
        Err(e) => {
            let mut response = Failure::new("request", e).response();
            if request.verbose {
                response["jobs"] = json!([]);
            }
            return response;
        }
    };
    if request.action == Action::Preview {
        return json!({"schema": RESULT, "status": "preview", "jobs": plan.jobs});
    }
    let mut started = 0;
    let mut response = match execute::build(&request, &plan, &mut started) {
        Ok(()) => json!({
            "schema": RESULT, "status": "ok", "program": "program", "artifacts": plan.artifacts
        }),
        Err(e) => e.response(),
    };
    if request.verbose {
        response["jobs"] = json!(plan.jobs[..started]);
    }
    response
}

fn main() -> ExitCode {
    let response = match serde_json::from_reader(io::stdin().lock()) {
        Ok(request) => run(request),
        Err(e) => Failure::new("request", e).response(),
    };
    println!("{response}");
    if response["status"] == "error" {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn example() -> Value {
        json!({
            "schema":"llvqm.link/1", "action":"preview", "hostLto":false, "saveTemps":true,
            "target":{"os":"linux", "cpu":"x86_64", "minimum":null},
            "input":{"kind":"qir/1", "parts":2},
            "tools":{"clang":"cc", "llvmLink":"merge", "opt":"verify"}
        })
    }

    #[test]
    fn preview_orders_numeric_parts_and_uses_stdin() {
        let mut doc = example();
        doc["input"]["parts"] = json!(11);
        let result = run(serde_json::from_value(doc).unwrap());
        let jobs = result["jobs"].as_array().unwrap();
        assert_eq!(jobs[0]["stdin"], "in/host.c");
        for n in 0..11 {
            assert_eq!(jobs[n + 1]["stdin"], format!("in/part{n}.qir"));
            assert_eq!(jobs[12]["argv"][n + 2], format!("out/part{n}.bc"));
        }
        assert_eq!(jobs[12]["argv"][1], "out/host.bc");
        assert_eq!(jobs[13]["phase"], "verify");
        assert_eq!(jobs[14]["phase"], "assembly");
        assert_eq!(jobs[15]["phase"], "link");
    }

    #[test]
    fn preview_macos_without_temps() {
        let mut doc = example();
        doc["target"] = json!({"os":"macos","cpu":"arm64","minimum":"15.0"});
        doc["saveTemps"] = json!(false);
        let result = run(serde_json::from_value(doc).unwrap());
        let jobs = result["jobs"].as_array().unwrap();
        assert_eq!(jobs.len(), 6);
        assert_eq!(
            jobs[4]["argv"],
            json!([
                "verify",
                "-passes=verify",
                "-disable-output",
                "out/linked.bc"
            ])
        );
        assert_eq!(
            jobs[5]["argv"],
            json!([
                "cc",
                "-arch",
                "arm64",
                "-mmacosx-version-min=15.0",
                "-O2",
                "out/linked.bc",
                "-lm",
                "-o",
                "out/program"
            ])
        );
    }

    #[test]
    fn control_preserves_units_and_selects_initializer() {
        let mut doc = example();
        doc["tools"] = json!({"leanc":"cc", "runtime":"runtime.a"});
        doc["input"] = json!({"kind":"control/2", "portable":false,
                              "units":["Hit","Decide","LLVQMHostMain"]});
        let preview = |v: &Value| run(serde_json::from_value(v.clone()).unwrap());
        let result = preview(&doc);
        for i in 0..3 {
            assert_eq!(
                result["jobs"][i]["argv"],
                json!([
                    "cc",
                    "-O2",
                    "-ffp-contract=off",
                    "-c",
                    format!("in/unit{i}.c"),
                    "-o",
                    format!("out/unit{i}.o")
                ])
            );
        }
        assert_eq!(
            result["jobs"][3]["argv"],
            json!([
                "cc",
                "out/unit0.o",
                "out/unit1.o",
                "out/unit2.o",
                "runtime.a",
                "-o",
                "out/program"
            ])
        );
        for units in [
            json!([]),
            json!(["Hit"]),
            json!(["Hit", "Hit", "LLVQMHostMain"]),
            json!(["LLVQMHostMain"]),
        ] {
            let mut bad = doc.clone();
            bad["input"]["units"] = units;
            assert_eq!(preview(&bad)["error"]["phase"], "request");
        }
        doc["tools"]["minimalInit"] = json!("init.a");
        assert_eq!(preview(&doc)["error"]["phase"], "request");
        doc["input"] = json!({"kind":"control/2","portable":true,"units":["LLVQMHostMain"]});
        assert_eq!(
            preview(&doc)["jobs"][0]["argv"],
            json!([
                "cc",
                "-O2",
                "-ffp-contract=off",
                "in/unit0.c",
                "runtime.a",
                "init.a",
                "-o",
                "out/program"
            ])
        );
    }

    #[test]
    fn linux_lto_forwards_individual_modules_and_override() {
        let mut doc = example();
        doc["hostLto"] = json!(true);
        doc["ltoLinker"] = json!("/custom path/ld.lld");
        let result = run(serde_json::from_value(doc.clone()).unwrap());
        let jobs = result["jobs"].as_array().unwrap();
        assert_eq!(jobs[0]["argv"][2], "-flto=full");
        assert_eq!(jobs[3]["phase"], "llvm-link");
        assert_eq!(jobs[4]["phase"], "verify");
        assert_eq!(
            jobs[6]["argv"],
            json!([
                "cc",
                "-O2",
                "-flto=full",
                "-fuse-ld=lld",
                "--ld-path=/custom path/ld.lld",
                "-Xlinker",
                "out/host.bc",
                "-Xlinker",
                "out/part0.bc",
                "-Xlinker",
                "out/part1.bc",
                "-Xlinker",
                "--lto-obj-path=out/host-lto.o",
                "-lm",
                "-o",
                "out/program"
            ])
        );
        doc["hostLto"] = json!(false);
        assert_eq!(run(serde_json::from_value(doc).unwrap())["status"], "error");
    }

    #[test]
    fn sdk_control_uses_host_clang_and_keeps_archives_native() {
        let mut doc = example();
        doc["hostLto"] = json!(true);
        doc["input"] = json!({"kind":"control/2","portable":false,"units":["Hit","LLVQMHostMain"]});
        doc["tools"] = json!({"xcrun":"xcrun","sdk":"/target sdk","runtime":"runtime.a",
            "archives":["/target sdk/lib/lean/libInit.a","/target sdk/lib/libgmp.a"]});
        let preview = |v: &Value| run(serde_json::from_value(v.clone()).unwrap());
        assert_eq!(preview(&doc)["status"], "error"); // Linux
        for cpu in ["x86_64", "arm64"] {
            doc["target"] = json!({"os":"macos","cpu":cpu,"minimum":"15.0"});
            let result = preview(&doc);
            let jobs = &result["jobs"];
            assert_eq!(jobs[0]["stdin"], "in/unit0.c");
            assert_eq!(jobs[1]["stdin"], "in/unit1.c");
            assert_eq!(
                jobs[2]["argv"],
                json!([
                    "xcrun",
                    "--sdk",
                    "macosx",
                    "clang",
                    "-arch",
                    cpu,
                    "-mmacosx-version-min=15.0",
                    "-ffp-contract=off",
                    "-fvisibility=hidden",
                    "-I",
                    "/target sdk/include",
                    "-O2",
                    "-flto=full",
                    "-Xlinker",
                    "out/unit0.bc",
                    "-Xlinker",
                    "out/unit1.bc",
                    "-Xlinker",
                    "-object_path_lto",
                    "-Xlinker",
                    "out/host-lto.o",
                    "runtime.a",
                    "/target sdk/lib/lean/libInit.a",
                    "/target sdk/lib/libgmp.a",
                    "-lc++",
                    "-Wl,-dead_strip",
                    "-Wl,-fatal_warnings",
                    "-o",
                    "out/program"
                ])
            );
        }
        for libs in [
            json!([]),
            json!(["/other/lib/libInit.a"]),
            json!(["/target sdk/lib/lean/libinitialize_minimal.a"]),
        ] {
            doc["tools"]["archives"] = libs;
            assert_eq!(preview(&doc)["status"], "error");
        }
    }

    #[test]
    fn reject_ambiguous_requests() {
        let duplicate = example()
            .to_string()
            .replace(r#""parts":2"#, r#""parts":1,"parts":2"#);
        assert!(serde_json::from_str::<Request>(&duplicate).is_err());
        for count in [json!(0), json!(-1), json!(true), json!("2")] {
            let mut doc = example();
            doc["input"]["parts"] = count;
            assert!(serde_json::from_value::<Request>(doc).is_err());
        }
    }

    #[test]
    fn unsupported_modes_fail_without_a_plan() {
        for (path, value) in [
            ("/schema", json!("llvqm.link/2")),
            (
                "/input",
                json!({"kind":"control/2", "portable":true, "units":["LLVQMHostMain"]}),
            ),
            ("/tools", json!({"leanc":"leanc","runtime":"runtime.a"})),
            ("/target/minimum", json!("15.0")),
        ] {
            let mut doc = example();
            *doc.pointer_mut(path).unwrap() = value;
            let result = run(serde_json::from_value(doc).unwrap());
            assert_eq!(result["error"]["phase"], "request");
            assert!(result.get("jobs").is_none());
        }
    }
}
