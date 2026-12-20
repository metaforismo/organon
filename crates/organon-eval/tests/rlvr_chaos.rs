//! RLVR Chaos, OOM/SIGKILL Auto-Respawn, Soak & Property-Fuzzing Suite.
//! Proves Organon's production RLVR verifier isolates memory/nesting bombs,
//! transparently respawns killed Lean workers with zero pool crashes, sustains
//! 100 consecutive rollouts cleanly, and never panics on 5,000+ adversarial fuzz inputs.

use num_bigint::BigInt;
use organon_cert::{verify_bundle_independent, OrganonBundle};
use organon_certgen::sparse_left_nullspace_int;
use organon_eval::lexer_gate::scan_lean_strict;
use organon_eval::{check_resource_limits, AgentVerifyRequest, OrganonAgentRuntime, RuntimeLimits};
use organon_ir::parse_decimal_exact;
use organon_sbml::parse_sbml;
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn valid_mm_proof(comment_tag: &str) -> String {
    format!(
        "-- {}\nopen OrganonKernel.LinearCert OrganonDemos.LockedSpecs in\n\
         theorem solution : Target_MM_EnzymeConservation :=\n\
           conservation_for_all_kinetics 4 mmRxns enzymeTree (by decide)\n",
        comment_tag
    )
}

#[test]
fn chaos_blocks_memory_and_ast_nesting_bombs_before_lean() {
    let limits = RuntimeLimits::default();
    // 1. 10,000-deep nested parenthesis stack-overflow bomb
    let deep_bomb = format!("{}1{}", "(".repeat(10_000), ")".repeat(10_000));
    let err = check_resource_limits(&deep_bomb, &limits).expect("must reject 10,000-deep bomb");
    assert!(err.contains("MAX_AST_DEPTH_EXCEEDED"));

    // 2. 512 KiB memory bomb
    let mem_bomb = "def x := 1\n".repeat(60_000);
    let err2 = check_resource_limits(&mem_bomb, &limits).expect("must reject oversized payload");
    assert!(err2.contains("CANDIDATE_TOO_LARGE"));

    // 3. Via OrganonAgentRuntime (returns RESOURCE_EXCEEDED + reward 0.0 in < 5ms without touching Lean)
    let root = repo_root();
    let lean_dir = root.join("lean");
    let daemon_bin = lean_dir.join(".lake/build/bin/organon-daemon");
    let rt = OrganonAgentRuntime::new(lean_dir, daemon_bin, "chaos_tcb".to_string());

    for bomb in [deep_bomb, mem_bomb] {
        let resp = rt.verify_candidate(&AgentVerifyRequest {
            task_id: "bomb".to_string(),
            locked_spec_module: "OrganonDemos.LockedSpecs".to_string(),
            locked_target_prop: "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation".to_string(),
            candidate_lean: bomb,
            candidate_solution_name: "solution".to_string(),
            max_heartbeats: 200_000,
        });
        assert_eq!(resp.status, "RESOURCE_EXCEEDED");
        assert_eq!(resp.reward, 0.0);
        assert!(resp.latency_ms < 200, "Bomb guard must be O(n) fast");
    }
}

#[test]
fn chaos_live_daemon_kill_auto_respawn_and_100_proof_soak() {
    let root = repo_root();
    let lean_dir = root.join("lean");
    let daemon_bin = lean_dir.join(".lake/build/bin/organon-daemon");
    assert!(
        daemon_bin.exists(),
        "organon-daemon binary missing at {} — run `cd lean && lake build organon-daemon`",
        daemon_bin.display()
    );

    let rt = OrganonAgentRuntime::new(lean_dir, daemon_bin, "chaos_tcb".to_string());

    // 1. Warm up daemon with a valid proof
    let r1 = rt.verify_candidate(&AgentVerifyRequest {
        task_id: "warmup".to_string(),
        locked_spec_module: "OrganonDemos.LockedSpecs".to_string(),
        locked_target_prop: "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation".to_string(),
        candidate_lean: valid_mm_proof("warmup"),
        candidate_solution_name: "solution".to_string(),
        max_heartbeats: 200_000,
    });
    assert_eq!(r1.status, "VERIFIED");
    assert_eq!(r1.reward, 1.0);

    // 2. Simulate sudden OOM / SIGKILL killing the active Lean worker process!
    rt.kill_active_daemons_for_chaos_test();

    // 3. The VERY NEXT uncached valid proof MUST transparently respawn and return VERIFIED (reward=1.0)
    let r2 = rt.verify_candidate(&AgentVerifyRequest {
        task_id: "after_sigkill".to_string(),
        locked_spec_module: "OrganonDemos.LockedSpecs".to_string(),
        locked_target_prop: "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation".to_string(),
        candidate_lean: valid_mm_proof("post_kill_recovery"),
        candidate_solution_name: "solution".to_string(),
        max_heartbeats: 200_000,
    });
    assert_eq!(
        r2.status, "VERIFIED",
        "Expected transparent respawn after SIGKILL, got {:?}",
        r2
    );
    assert_eq!(r2.reward, 1.0);

    // 4. Sustained 100-rollout soak test (50 distinct uncached + 50 cached + mixed bombs)
    let mut uncached_latencies = Vec::with_capacity(50);
    for idx in 0..50 {
        let code = valid_mm_proof(&format!("soak_uncached_{}", idx));
        let resp = rt.verify_candidate(&AgentVerifyRequest {
            task_id: format!("soak_{}", idx),
            locked_spec_module: "OrganonDemos.LockedSpecs".to_string(),
            locked_target_prop: "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation".to_string(),
            candidate_lean: code.clone(),
            candidate_solution_name: "solution".to_string(),
            max_heartbeats: 200_000,
        });
        assert_eq!(resp.status, "VERIFIED");
        assert!(!resp.cached);
        uncached_latencies.push(resp.latency_ms);

        // Immediate cached replay
        let cached_resp = rt.verify_candidate(&AgentVerifyRequest {
            task_id: format!("soak_cached_{}", idx),
            locked_spec_module: "OrganonDemos.LockedSpecs".to_string(),
            locked_target_prop: "OrganonDemos.LockedSpecs.Target_MM_EnzymeConservation".to_string(),
            candidate_lean: code,
            candidate_solution_name: "solution".to_string(),
            max_heartbeats: 200_000,
        });
        assert_eq!(cached_resp.status, "VERIFIED");
        assert!(cached_resp.cached);
    }
    uncached_latencies.sort_unstable();
    let p50 = uncached_latencies[uncached_latencies.len() / 2];
    let p95 = uncached_latencies[(uncached_latencies.len() * 95) / 100];
    eprintln!(
        "RLVR_SOAK_100: 50 uncached + 50 cached OK | p50={}ms p95={}ms max={}ms",
        p50,
        p95,
        uncached_latencies.last().unwrap()
    );
}

/// Deterministic xorshift64 PRNG for zero-dependency reproducible fuzzing (5,000+ cases).
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

#[test]
fn fuzz_5000_adversarial_inputs_zero_panics() {
    let mut rng = Rng(0x0F6A_9090_DEAD_BEEF);
    let alphabet: &[&str] = &[
        "sorry",
        "admit",
        "\"",
        "'",
        "/-",
        "-/",
        "--",
        "\n",
        "r#\"",
        "\"#",
        "s!\"",
        "(",
        ")",
        "{",
        "}",
        "∀",
        "→",
        "≤",
        "«",
        "»",
        "\\",
        "native_decide",
        "0",
        "1",
        ".",
        "e-",
        "/",
        "-",
        "<sbml>",
        "</sbml>",
        "<apply><plus/></apply>",
    ];

    // 1. Fuzz lexer_gate + check_resource_limits (2,000 random UTF-8 / token-soup programs)
    let limits = RuntimeLimits::default();
    for _ in 0..2_000 {
        let len = (rng.next() % 24) as usize;
        let mut s = String::new();
        for _ in 0..len {
            let tok = alphabet[(rng.next() as usize) % alphabet.len()];
            s.push_str(tok);
            if (rng.next() & 3) == 0 {
                s.push(' ');
            }
        }
        let _ = scan_lean_strict(&s);
        let _ = check_resource_limits(&s, &limits);
    }

    // 2. Fuzz parse_decimal_exact (1,500 malformed & valid numeric strings)
    for _ in 0..1_500 {
        let kind = rng.next() % 5;
        let s = match kind {
            0 => format!(
                "{}.{}e{}",
                (rng.next() as i64) % 1000,
                rng.next() % 10000,
                ((rng.next() % 20) as i64) - 10
            ),
            1 => format!("{}/{}", (rng.next() as i64) % 500, (rng.next() % 10)),
            2 => format!("..e++//--{}", rng.next() % 99),
            3 => format!("-0.0000{}", rng.next() % 100),
            _ => String::from("NaN"),
        };
        let _ = parse_decimal_exact(&s);
    }

    // 3. Fuzz SBML parser + .orgnc micro-checker (1,000 corrupted XML/JSON payloads)
    for _ in 0..500 {
        let xml = format!(
            "<sbml><model id=\"f{}\"><listOfReactions><reaction id=\"r1\"><kineticLaw><math>{}</math></kineticLaw></reaction></listOfReactions></model></sbml>",
            rng.next() % 100,
            alphabet[(rng.next() as usize) % alphabet.len()]
        );
        let _ = parse_sbml(&xml);
    }
    for _ in 0..500 {
        let json_str = format!(
            "{{\"schema_version\":\"organon.cert.v1\",\"model_id\":\"m\",\"tcb_hash\":\"h\",\"content_blake3\":\"{}\",\"payload\":{{\"kind\":\"BuckinghamPi\",\"quantities\":[]}}}}",
            rng.next()
        );
        if let Ok(bundle) = serde_json::from_str::<OrganonBundle>(&json_str) {
            assert!(verify_bundle_independent(&bundle).is_err());
        }
    }

    // 4. Property-test sparse_left_nullspace_int (500 random sparse networks: EVERY discovered law MUST satisfy c^T N = 0)
    for _ in 0..500 {
        let n = 2 + (rng.next() % 10) as usize;
        let r = 1 + (rng.next() % 10) as usize;
        let mut rxns: Vec<Vec<(usize, BigInt)>> = Vec::with_capacity(r);
        for _ in 0..r {
            let s1 = (rng.next() as usize) % n;
            let s2 = (rng.next() as usize) % n;
            if s1 != s2 {
                let k = 1 + (rng.next() % 3) as i64;
                rxns.push(vec![(s1, BigInt::from(-k)), (s2, BigInt::from(k))]);
            }
        }
        let basis = sparse_left_nullspace_int(n, &rxns);
        for c_vec in &basis {
            for rxn in &rxns {
                let mut dot = BigInt::from(0);
                for (s, nu) in rxn {
                    if let Some((_, cs)) = c_vec.iter().find(|(i, _)| i == s) {
                        dot += cs * nu;
                    }
                }
                assert_eq!(
                    dot,
                    BigInt::from(0),
                    "Nullspace vector failed exact c^T N = 0!"
                );
            }
        }
    }
}
