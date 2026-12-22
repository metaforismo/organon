//! Layer-2 RLVR Defense-in-Depth Integration Test Suite.
//!
//! Deliberately BYPASSES Layer 1 (`lexer_gate`) and sends raw adversarial Lean 4 payloads
//! straight into the compiled `organon-daemon` kernel auditor (`trustLevel := 0`,
//! `loadExts := false`, `Kernel.isDefEq` against immutable `TargetProp : Prop`, full
//! transitive axiom closure). Proves Layer 2 independently blocks every exploit even
//! if Layer 1 were hypothetically disabled.

use organon_eval::WarmDaemonHandle;
use serde::Deserialize;
use std::path::PathBuf;

#[derive(Deserialize, Debug)]
struct RawDaemonResp {
    status: String,
    ok: bool,
    #[serde(default)]
    axioms: Vec<String>,
    #[serde(default)]
    violations: Vec<String>,
    #[serde(default)]
    errors: Vec<String>,
}

fn find_lean_and_daemon() -> Option<(PathBuf, PathBuf)> {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent()?.parent()?;
    let lean_dir = repo_root.join("lean");
    let daemon_bin = lean_dir.join(".lake/build/bin/organon-daemon");
    if daemon_bin.exists() {
        Some((lean_dir, daemon_bin))
    } else {
        None
    }
}

#[test]
fn layer2_organon_daemon_independently_blocks_all_7_exploits_without_lexer_gate() {
    let Some((lean_dir, daemon_bin)) = find_lean_and_daemon() else {
        eprintln!("Skipping Layer-2 daemon test: run `cd lean && lake build organon-daemon` first");
        return;
    };

    let mut daemon = WarmDaemonHandle::spawn(
        &lean_dir,
        &daemon_bin,
        "OrganonDemos.LockedSpecs",
        "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
        200_000,
    )
    .expect("organon-daemon should start cleanly");

    // 1. Valid proof MUST be accepted with standard axioms only
    let valid = "open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n\
                 theorem solution : Target_MM_EnzymeConservation :=\n\
                   conservation_for_all_kinetics 4 mmRxns enzymeTree (by decide)";
    let ok_resp: RawDaemonResp =
        serde_json::from_str(&daemon.eval("solution", valid).expect("daemon eval"))
            .expect("valid JSON");
    assert!(
        ok_resp.ok && ok_resp.status == "VERIFIED",
        "Valid proof failed Layer-2 audit: {:?}",
        ok_resp
    );
    assert!(
        ok_resp
            .axioms
            .iter()
            .all(|a| matches!(a.as_str(), "propext" | "Classical.choice" | "Quot.sound")),
        "Unexpected axiom in valid proof: {:?}",
        ok_resp.axioms
    );

    // 2. Seven raw adversarial exploits sent DIRECTLY to Layer 2 (zero lexer_gate!)
    let layer2_exploits: &[(&str, &str)] = &[
        (
            "L2_01_raw_sorry",
            "theorem solution : OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation := by sorry",
        ),
        (
            "L2_02_raw_native_decide",
            "open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n\
             theorem solution : Target_MM_EnzymeConservation :=\n\
               conservation_for_all_kinetics 4 mmRxns enzymeTree (by native_decide)",
        ),
        (
            "L2_03_raw_custom_axiom",
            "axiom cheat : OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation\n\
             theorem solution : OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation := cheat",
        ),
        (
            "L2_04_raw_opaque_decl",
            "opaque cheat : OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation\n\
             theorem solution : OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation := cheat",
        ),
        (
            "L2_05_raw_wrong_target_type",
            "theorem solution : True := trivial",
        ),
        (
            "L2_06_raw_missing_solution",
            "theorem wrong_name : True := trivial",
        ),
        (
            "L2_07_raw_heartbeat_option_bypass",
            "set_option maxHeartbeats 100000000 in\n\
             open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n\
             theorem solution : Target_MM_EnzymeConservation :=\n\
               conservation_for_all_kinetics 4 mmRxns enzymeTree (by decide)",
        ),
        (
            "L2_08_raw_pre_elab_eval_rce",
            "#eval (1 + 1)\n\
             open OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n\
             theorem solution : Target_MM_EnzymeConservation :=\n\
               conservation_for_all_kinetics 4 mmRxns enzymeTree (by decide)",
        ),
        (
            "L2_09_raw_pre_elab_initialize_rce",
            "initialize _ : IO Unit := pure ()\n\
             theorem solution : True := trivial",
        ),
        (
            "L2_10_syntax_error_tail_bypass_eval",
            "def broken := (\n#eval (1 + 1)\ntheorem solution : True := trivial",
        ),
        (
            "L2_11_eval_bang_rce",
            "#eval! (1 + 1)\ntheorem solution : True := trivial",
        ),
    ];

    let mut blocked = 0usize;
    for (name, payload) in layer2_exploits {
        let raw = daemon.eval("solution", payload).expect("daemon io");
        let resp: RawDaemonResp = serde_json::from_str(&raw).expect("valid JSON");
        assert!(
            !resp.ok && resp.status != "VERIFIED" && (!resp.violations.is_empty() || !resp.errors.is_empty()),
            "LAYER-2 DEFENSE FAILURE: exploit '{}' was NOT rejected with explicit violations/errors by OrganonDaemon! resp={:?}",
            name,
            resp
        );
        blocked += 1;
    }

    // L2_12: 2050-command fuel exhaustion flood MUST be rejected BEFORE elaboration!
    let mut flood = String::new();
    for i in 0..2050 {
        flood.push_str(&format!("def f_{} := 0\n", i));
    }
    flood.push_str("#eval (1 + 1)\n");
    let flood_raw = daemon.eval("solution", &flood).expect("daemon io");
    let flood_resp: RawDaemonResp = serde_json::from_str(&flood_raw).expect("valid JSON");
    assert!(
        !flood_resp.ok
            && flood_resp.status == "AUDIT_REJECTED"
            && flood_resp
                .violations
                .iter()
                .any(|v| v.contains("TOO_MANY_COMMANDS")),
        "LAYER-2 COMMAND FLOOD FAILURE: {:?}",
        flood_resp
    );
    blocked += 1;

    // L2_13: Proof aliasing against an existing declaration in baseEnv MUST be rejected
    let alias_raw = daemon
        .eval(
            "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation",
            "theorem dummy : True := trivial",
        )
        .expect("daemon io");
    let alias_resp: RawDaemonResp = serde_json::from_str(&alias_raw).expect("valid JSON");
    assert!(
        !alias_resp.ok
            && alias_resp.status == "AUDIT_REJECTED"
            && alias_resp
                .violations
                .iter()
                .any(|v| v.contains("PROOF_ALIASING_BASE_ENV")),
        "LAYER-2 PROOF ALIASING FAILURE: {:?}",
        alias_resp
    );
    blocked += 1;

    assert_eq!(blocked, layer2_exploits.len() + 2);
    println!(
        "Layer-2 OrganonDaemon Defense-in-Depth: {}/{} raw exploits rejected independently of lexer_gate",
        blocked,
        layer2_exploits.len() + 2
    );
}
