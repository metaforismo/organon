//! Agent-Native Organon MCP Server (JSON-RPC 2.0 over stdio, protocol `2024-11-05`).
//! Exposes 8 atomic, token-budgeted, idempotent tools designed for autonomous AI research agents
//! (Claude Code, Codex, Gemini CLI, and frontier RLVR pipelines).

use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};
use organon_cegis::{
    physics_cegis::{synthesize_dimensional_physics_correction, PhysicalQuantitySpec},
    synthesize_minimal_mechanism_repairs, ObservedPhenomenon,
};
use organon_cellml::{audit_cellml_dimensions, parse_cellml};
use organon_cert::{
    parse_expr_q, verify_bundle_independent, CertExprQ, CertIntervalQ, CertPicardStep, CertPolyQ,
    CertificatePayload, OrganonBundle,
};
use organon_certgen::{
    emit_expr_picard_trajectory_module, emit_picard2_trajectory_module,
    emit_picard_trajectory_module, emit_sparse_crnt_module, emit_thermo_potential_module,
    emit_thomas_module, sanitize_lean_ident, scale_sparse_rxns_to_int, sparse_left_nullspace_int,
};
use organon_dsl::{compile_orgn, parse_orgn};
use organon_eval::{generate_semantic_mutants, AgentVerifyRequest, OrganonAgentRuntime};
use organon_falsify::compute_scalable_blame;
use organon_ir::{parse_decimal_exact, UnitDim};
use organon_numerics::{
    integrate_coupled_expr_picard, integrate_coupled_picard, integrate_coupled_picard_order2,
    Interval, PolyQ, RationalInterval,
};
use organon_oed::{design_optimal_falsification_experiment, ExperimentCandidate};
use organon_sbml::parse_sbml;
use organon_sos::{
    add_scaled_poly_rat, cbf_safety_poly_rat, neg_lyapunov_derivative_rat, poly_rat_to_int,
    synthesize_auto_s_procedure_sos, synthesize_global_sos, synthesize_s_procedure_sos, PolyInt,
    PolyRat,
};
use organon_sym::{
    audit_boundary_positivity, compute_thomas_witness,
    jacobian_dim::{audit_model_dimensions, extract_conservative_interaction_graph},
};
use organon_thermo::{audit_model_second_law, FarkasThermoVerdict};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead, Read, Write};
use std::path::{Path, PathBuf};

const MAX_RPC_LINE_BYTES: usize = 16 * 1024 * 1024;

fn checked_interval(lo: f64, hi: f64, ctx: &str) -> Result<Interval, String> {
    if !lo.is_finite() || !hi.is_finite() {
        return Err(format!("Non-finite interval endpoint in {}", ctx));
    }
    if lo > hi {
        return Err(format!("Inverted interval [{}, {}] in {}", lo, hi, ctx));
    }
    Ok(Interval::new(lo, hi))
}

fn rat_to_f64_lossy(q: &num_rational::BigRational) -> f64 {
    match (q.numer().to_f64(), q.denom().to_f64()) {
        (Some(n), Some(d)) if d != 0.0 && n.is_finite() && d.is_finite() => n / d,
        _ => 0.0,
    }
}

#[derive(Deserialize)]
struct JsonRpcReq {
    #[allow(dead_code)]
    jsonrpc: String,
    id: Option<Value>,
    method: String,
    #[serde(default)]
    params: Value,
}

#[derive(Serialize)]
struct JsonRpcResp {
    jsonrpc: &'static str,
    id: Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    result: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<Value>,
}

fn tool_manifest() -> Value {
    json!({
        "tools": [
            {
                "name": "organon_inspect",
                "description": "Inspect an SBML (.xml) or Organon (.orgn) model in < 250 tokens: structural ModelClass, species/reaction counts, conservation count, 2nd-Law Farkas verdict, boundary positivity bugs, SI dimensional diagnostics, and Thomas summary.",
                "inputSchema": {
                    "type": "object",
                    "properties": { "path": { "type": "string" } },
                    "required": ["path"]
                }
            },
            {
                "name": "organon_certify",
                "description": "Certify structure (conservation, 2nd Law Farkas, Thomas, or .orgn Buckingham Pi), emit kernel-agnostic .orgnc certificates cross-verified in < 1 ms, and optionally write Lean 4 proofs.",
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "path": { "type": "string" },
                        "emit_cert_path": { "type": "string" },
                        "emit_lean_dir": { "type": "string" },
                        "tcb_hash": { "type": "string", "default": "organon-kernel-0.8" }
                    },
                    "required": ["path"]
                }
            },
            {
                "name": "organon_verify_lean",
                "description": "Spec-Locked RLVR verification through hardened lexer_gate + BLAKE3 cache + warm OrganonDaemon (trustLevel=0, Kernel.isDefEq, full transitive axiom closure). Returns compact < 180-token diagnostics with repair_hint.",
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "task_id": { "type": "string", "default": "mcp_task" },
                        "locked_spec_module": { "type": "string" },
                        "locked_target_prop": { "type": "string" },
                        "candidate_lean": { "type": "string" },
                        "candidate_solution_name": { "type": "string", "default": "solution" },
                        "max_heartbeats": { "type": "integer", "default": 200000 }
                    },
                    "required": ["locked_spec_module", "locked_target_prop", "candidate_lean"]
                }
            },
            {
                "name": "organon_falsify",
                "description": "Calibrated empirical falsification via QuickXplain + Reiter HST. Given assumption intervals/predictions and an experimental CI [exp_lo, exp_hi] with calibration risk delta, returns All-MUS culprits and minimal MCS repairs.",
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "assumptions": {
                            "type": "array",
                            "items": {
                                "type": "object",
                                "properties": {
                                    "id": { "type": "string" },
                                    "lo": { "type": "number" },
                                    "hi": { "type": "number" }
                                },
                                "required": ["id", "lo", "hi"]
                            }
                        },
                        "experimental_lo": { "type": "number" },
                        "experimental_hi": { "type": "number" },
                        "risk_delta": { "type": "number", "default": 0.01 },
                        "max_mus": { "type": "integer", "default": 16 }
                    },
                    "required": ["assumptions", "experimental_lo", "experimental_hi"]
                }
            },
            {
                "name": "organon_cegis_repair",
                "description": "Breakthrough synthesis: for biology (`mode='bio'`), synthesizes minimal missing regulatory edges reconciling an SBML model with observed oscillations/bistability; for physics (`mode='physics'`), synthesizes SI-dimensionally-homogeneous corrective operators from empirical residuals.",
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "mode": { "type": "string", "enum": ["bio", "physics"], "default": "bio" },
                        "sbml_path": { "type": "string" },
                        "observed": { "type": "string", "enum": ["oscillations", "bistability"] },
                        "quantities": { "type": "array" },
                        "target_dim": { "type": "object" },
                        "empirical_residuals": { "type": "array", "items": { "type": "number" } },
                        "max_total_degree": { "type": "integer", "default": 6 },
                        "top_k": { "type": "integer", "default": 5 }
                    }
                }
            },
            {
                "name": "organon_oed_design",
                "description": "Active Optimal Experimental Design (OED): selects the next lab experiment maximizing guaranteed worst-case falsification of competing hypotheses under sensor error.",
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "hypotheses": { "type": "array", "items": { "type": "string" } },
                        "experiments": {
                            "type": "array",
                            "items": {
                                "type": "object",
                                "properties": {
                                    "experiment_id": { "type": "string" },
                                    "control_description": { "type": "string" },
                                    "lab_cost": { "type": "number" },
                                    "sensor_half_width": { "type": "number" },
                                    "predictions": {
                                        "type": "object",
                                        "description": "Map hypothesis_id -> [lo, hi]"
                                    }
                                },
                                "required": ["experiment_id", "control_description", "lab_cost", "sensor_half_width", "predictions"]
                            }
                        }
                    },
                    "required": ["hypotheses", "experiments"]
                }
            },
            {
                "name": "organon_mutate_eval",
                "description": "Semantic Mutation Testing on an SBML model: generates physically corrupted stoichiometric/compartment mutants and tests how many invalidate the model's certified conservation invariants.",
                "inputSchema": {
                    "type": "object",
                    "properties": { "sbml_path": { "type": "string" } },
                    "required": ["sbml_path"]
                }
            },
            {
                "name": "organon_verify_cert",
                "description": "Independently verify any kernel-agnostic .orgnc certificate JSON file (BLAKE3 digest + exact arithmetic micro-checker in < 1 ms, zero Lean dependency).",
                "inputSchema": {
                    "type": "object",
                    "properties": { "cert_path": { "type": "string" } },
                    "required": ["cert_path"]
                }
            },
            {
                "name": "organon_certify_ode",
                "description": "Certify a coupled nonlinear ODE system via exact outward-rounded Picard-Lindelöf (order=1, order=2 Taylor-Picard with 10x-100x wrapping reduction, or general expr_rhs supporting rational P/Q and sin/cos/exp), cross-verify via .orgnc (< 1 ms), and optionally emit a zero-sorry Lean 4 module.",
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "model_id": { "type": "string", "default": "picard_ode" },
                        "order": { "type": "integer", "enum": [1, 2], "default": 1 },
                        "rhs": {
                            "type": "array",
                            "description": "List of polynomial equations; each polynomial is [[monomial, exact_coeff_str], ...]."
                        },
                        "expr_rhs": {
                            "type": "array",
                            "description": "Optional general nonlinear expression ASTs supporting Div, Sin, Cos, Exp (overrides rhs)."
                        },
                        "y0": {
                            "type": "array",
                            "description": "Initial exact rational intervals [[lo_str, hi_str], ...]."
                        },
                        "step_h": { "type": "string", "description": "Exact step size, e.g. '1/20' or '0.05'." },
                        "steps": { "type": "integer", "default": 10 },
                        "grid_den": { "type": "integer", "default": 10000 },
                        "emit_cert_path": { "type": "string" },
                        "emit_lean_path": { "type": "string" }
                    },
                    "required": ["y0", "step_h"]
                }
            },
            {
                "name": "organon_certify_sos",
                "description": "Automatically synthesize an exact Sum-of-Squares (SOS) / Positivstellensatz certificate (direct potential boundedness, Lyapunov stability -V̇ >= 0, or Control Barrier Function ḣ + αh >= 0) via Dykstra PSD projection + exact rational pivoted LDL^T, cross-verified via .orgnc (< 1 ms) and emittable to zero-sorry Lean 4 OrganonKernel.Poly.SOS.",
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "model_id": { "type": "string", "default": "sos_cert" },
                        "mode": { "type": "string", "enum": ["direct", "lyapunov", "cbf"], "default": "direct" },
                        "target": { "type": "array", "description": "Target polynomial [[mono, coeff_str], ...] for mode='direct'." },
                        "rhs": { "type": "array", "description": "ODE RHS polynomials for mode='lyapunov' or 'cbf'." },
                        "v_poly": { "type": "array", "description": "Lyapunov polynomial V(x) for mode='lyapunov'." },
                        "offset_c": { "type": "string", "description": "Optional dissipativity offset C for C - V̇ >= 0." },
                        "h_poly": { "type": "array", "description": "Barrier polynomial h(x) for mode='cbf'." },
                        "alpha": { "type": "string", "default": "1", "description": "CBF decay rate α for ḣ + αh >= 0." },
                        "auto_constraint": { "type": "array", "description": "Optional domain polynomial g(x) >= 0 for automatic S-procedure multiplier discovery (exact rational λ > 0)." },
                        "constraints": { "type": "array", "description": "Optional S-procedure constraints [{poly, multiplier}]." },
                        "max_iters": { "type": "integer", "default": 1500 },
                        "emit_cert_path": { "type": "string" },
                        "emit_lean_path": { "type": "string" }
                    }
                }
            }
        ]
    })
}

fn resource_manifest() -> Value {
    json!({
        "resources": [
            {
                "uri": "organon://docs/agents",
                "name": "AGENTS.md",
                "description": "Non-negotiable Organon engineering invariants, fast commands, and Break-to-Prove contract verification rules.",
                "mimeType": "text/markdown"
            },
            {
                "uri": "organon://docs/skill",
                "name": "organon-science SKILL.md",
                "description": "4-step autonomous scientific discovery & verification workflow skill.",
                "mimeType": "text/markdown"
            },
            {
                "uri": "organon://docs/threat-model",
                "name": "THREAT_MODEL.md",
                "description": "Trust boundaries across OrganonKernel, .orgnc micro-checker, RLVR 3-layer gate, and synthesis oracles.",
                "mimeType": "text/markdown"
            },
            {
                "uri": "organon://spec/rlvr-v1",
                "name": "RLVR Protocol v1 JSON Schema",
                "description": "Strict schema for spec-locked RLVR verification requests and compact diagnostics.",
                "mimeType": "application/json"
            },
            {
                "uri": "organon://spec/orgnc-v1",
                "name": ".orgnc Certificate v1 JSON Schema",
                "description": "Schema for kernel-agnostic BLAKE3-sealed scientific certificate bundles.",
                "mimeType": "application/json"
            }
        ]
    })
}

fn read_resource(uri: &str, repo_root: &Path) -> Result<Value, String> {
    let rel_path = match uri {
        "organon://docs/agents" => ("AGENTS.md", "text/markdown"),
        "organon://docs/skill" => ("skills/organon-science/SKILL.md", "text/markdown"),
        "organon://docs/threat-model" => ("THREAT_MODEL.md", "text/markdown"),
        "organon://spec/rlvr-v1" => ("spec/rlvr-protocol-v1.json", "application/json"),
        "organon://spec/orgnc-v1" => ("spec/orgnc-v1.schema.json", "application/json"),
        other => return Err(format!("Unknown resource URI: {}", other)),
    };
    let full_path = repo_root.join(rel_path.0);
    let text = std::fs::read_to_string(&full_path)
        .map_err(|e| format!("Failed reading {}: {}", full_path.display(), e))?;
    Ok(json!({
        "contents": [{
            "uri": uri,
            "mimeType": rel_path.1,
            "text": text
        }]
    }))
}

fn prompt_manifest() -> Value {
    json!({
        "prompts": [
            {
                "name": "scientific_breakthrough_loop",
                "description": "Run the full 4-step Organon discovery workflow (inspect -> certify -> falsify -> CEGIS + OED) on a scientific model.",
                "arguments": [{ "name": "model_path", "required": true }]
            },
            {
                "name": "break_to_prove_audit",
                "description": "Apply the Rattle Break-to-Prove discipline: deliberately inject plausible bugs into a certificate or theorem contract and verify tests reject every mutant.",
                "arguments": [{ "name": "target_module", "required": true }]
            }
        ]
    })
}

fn get_prompt(name: &str, args: &Value) -> Result<Value, String> {
    match name {
        "scientific_breakthrough_loop" => {
            let model_path = args
                .get("model_path")
                .and_then(|v| v.as_str())
                .unwrap_or("<model_path>");
            Ok(json!({
                "messages": [{
                    "role": "user",
                    "content": {
                        "type": "text",
                        "text": format!(
                            "Execute the Organon scientific discovery loop on `{}`:\n\
                             1. Call `organon_inspect` to classify the model and check conservation, 2nd Law Farkas, positivity, and Thomas rules.\n\
                             2. Call `organon_certify` to seal & verify `.orgnc` certificates.\n\
                             3. If empirical data conflict with predictions, call `organon_falsify` (QuickXplain + Reiter HST) with explicit risk `delta`.\n\
                             4. Call `organon_cegis_repair` to synthesize minimal missing mechanisms and `organon_oed_design` to pick the next optimal discriminating experiment.",
                            model_path
                        )
                    }
                }]
            }))
        }
        "break_to_prove_audit" => {
            let target = args
                .get("target_module")
                .and_then(|v| v.as_str())
                .unwrap_or("<target_module>");
            Ok(json!({
                "messages": [{
                    "role": "user",
                    "content": {
                        "type": "text",
                        "text": format!(
                            "Audit `{}` using Organon's Break-to-Prove discipline: deliberately inject plausible logic bugs one at a time, confirm tests/Lean reject every single mutant, strengthen tests for any survivor, restore clean code, and report kill rate.",
                            target
                        )
                    }
                }]
            }))
        }
        other => Err(format!("Unknown prompt: {}", other)),
    }
}

fn dispatch_tool(name: &str, args: &Value, runtime: &OrganonAgentRuntime) -> Result<Value, String> {
    match name {
        "organon_inspect" => {
            let path = args
                .get("path")
                .or_else(|| args.get("sbml_path"))
                .and_then(|v| v.as_str())
                .ok_or("Missing required parameter: path")?;
            let text = std::fs::read_to_string(path).map_err(|e| format!("IO error: {}", e))?;
            if path.ends_with(".orgn") {
                let parsed = parse_orgn(&text).map_err(|e| e.to_string())?;
                let compiled =
                    compile_orgn(&parsed, &runtime.tcb_hash).map_err(|e| e.to_string())?;
                return Ok(json!({
                    "format": "orgn",
                    "model_id": compiled.model_id,
                    "domain": compiled.domain,
                    "regimes_verified": compiled.regimes_verified,
                    "certificates_verified": compiled.certificates.len(),
                    "blake3_hashes": compiled.certificates.iter().map(|c| &c.content_blake3).collect::<Vec<_>>()
                }));
            }
            if path.ends_with(".cellml") {
                let cmodel = parse_cellml(&text).map_err(|e| e.to_string())?;
                let dim_diags = audit_cellml_dimensions(&cmodel);
                return Ok(json!({
                    "format": "cellml",
                    "model_id": cmodel.name,
                    "variables_count": cmodel.variables.len(),
                    "odes_count": cmodel.odes.len(),
                    "algebraic_rules_count": cmodel.algebraic.len(),
                    "state_variables": cmodel.odes.iter().map(|o| &o.state_var).collect::<Vec<_>>(),
                    "dimensional_diagnostics": dim_diags
                }));
            }
            let model = parse_sbml(&text).map_err(|e| format!("SBML error: {}", e))?;
            let class = model.classify();
            let (dyn_sp, _, sparse_rxns_q) = model.dynamic_sparse_network();
            let (sparse_rxns_int, _) = scale_sparse_rxns_to_int(&sparse_rxns_q);
            let cons_basis = sparse_left_nullspace_int(dyn_sp.len(), &sparse_rxns_int);
            let pos_bugs = audit_boundary_positivity(&model);
            let dim_diags = audit_model_dimensions(&model);
            let thermo = audit_model_second_law(&model);
            let (jac_sp, edges, ambig) = extract_conservative_interaction_graph(&model);
            let thomas = compute_thomas_witness(jac_sp.len(), &edges);

            Ok(json!({
                "format": "sbml",
                "model_id": model.id,
                "model_class": format!("{:?}", class),
                "total_species": model.species.len(),
                "dynamic_species_count": dyn_sp.len(),
                "reactions_count": model.reactions.len(),
                "function_definitions_inlined": model.function_definitions_inlined,
                "conservation_laws_count": cons_basis.len(),
                "second_law_farkas": thermo,
                "positivity_bugs": pos_bugs,
                "dimensional_diagnostics": dim_diags,
                "thomas_summary": {
                    "is_dag": thomas.is_dag,
                    "no_negative_cycles": thomas.no_negative_cycles,
                    "ambiguous_jacobian_edges": ambig
                }
            }))
        }
        "organon_certify" => {
            let path = args
                .get("path")
                .and_then(|v| v.as_str())
                .ok_or("Missing required parameter: path")?;
            let tcb_hash = args
                .get("tcb_hash")
                .and_then(|v| v.as_str())
                .unwrap_or(&runtime.tcb_hash);
            let text = std::fs::read_to_string(path).map_err(|e| format!("IO error: {}", e))?;

            let mut bundles: Vec<OrganonBundle> = Vec::new();
            let mut lean_files: Vec<(String, String)> = Vec::new();

            if path.ends_with(".orgn") {
                let parsed = parse_orgn(&text).map_err(|e| e.to_string())?;
                let compiled = compile_orgn(&parsed, tcb_hash).map_err(|e| e.to_string())?;
                bundles.extend(compiled.certificates);
                lean_files.extend(compiled.lean_modules);
            } else {
                let model = parse_sbml(&text).map_err(|e| format!("SBML error: {}", e))?;
                let (dyn_sp, _, sparse_rxns_q) = model.dynamic_sparse_network();
                let (sparse_rxns_int, _) = scale_sparse_rxns_to_int(&sparse_rxns_q);
                let cons_basis = sparse_left_nullspace_int(dyn_sp.len(), &sparse_rxns_int);

                let rxns_str: Vec<Vec<(usize, String)>> = sparse_rxns_int
                    .iter()
                    .map(|r| r.iter().map(|(i, v)| (*i, v.to_string())).collect())
                    .collect();

                for (k, c_vec) in cons_basis.iter().enumerate() {
                    let b = OrganonBundle::seal(
                        format!("{}_cons_{}", model.id, k),
                        tcb_hash.to_string(),
                        CertificatePayload::SparseConservation {
                            n_dynamic: dyn_sp.len(),
                            sparse_rxns: rxns_str.clone(),
                            conservation_vec: c_vec
                                .iter()
                                .map(|(i, v)| (*i, v.to_string()))
                                .collect(),
                        },
                    );
                    verify_bundle_independent(&b)?;
                    bundles.push(b);
                }
                let safe_model_id = sanitize_lean_ident(&model.id);
                if !cons_basis.is_empty() {
                    let lean_crnt = emit_sparse_crnt_module(
                        &model.id,
                        dyn_sp.len(),
                        &sparse_rxns_int,
                        &cons_basis,
                    );
                    lean_files.push((format!("{}_CRNT.lean", safe_model_id), lean_crnt));
                }

                // 2nd Law Farkas certificate
                let dyn_set: BTreeSet<&str> = dyn_sp.iter().map(|s| s.as_str()).collect();
                let idx_map: BTreeMap<&str, usize> = dyn_sp
                    .iter()
                    .enumerate()
                    .map(|(i, s)| (s.as_str(), i))
                    .collect();
                let mut irrev_q = Vec::new();
                for rxn in &model.reactions {
                    if !rxn.reversible && rxn.is_closed_internal(&dyn_set) {
                        let mut net = BTreeMap::new();
                        for r in &rxn.reactants {
                            if let Some(&i) = idx_map.get(r.species_id.as_str()) {
                                *net.entry(i).or_insert_with(num_rational::BigRational::zero) -=
                                    &r.stoichiometry;
                            }
                        }
                        for p in &rxn.products {
                            if let Some(&i) = idx_map.get(p.species_id.as_str()) {
                                *net.entry(i).or_insert_with(num_rational::BigRational::zero) +=
                                    &p.stoichiometry;
                            }
                        }
                        let v: Vec<_> = net.into_iter().filter(|(_, q)| !q.is_zero()).collect();
                        if !v.is_empty() {
                            irrev_q.push(v);
                        }
                    }
                }
                let (irrev_int, _) = scale_sparse_rxns_to_int(&irrev_q);
                let irrev_str: Vec<Vec<(usize, String)>> = irrev_int
                    .iter()
                    .map(|r| r.iter().map(|(i, v)| (*i, v.to_string())).collect())
                    .collect();

                if !irrev_int.is_empty() {
                    match audit_model_second_law(&model) {
                        FarkasThermoVerdict::ThermodynamicallyConsistent {
                            chemical_potentials_mu,
                            ..
                        } => {
                            let mu_sparse: Vec<(usize, String)> = chemical_potentials_mu
                                .iter()
                                .enumerate()
                                .filter(|(_, s)| s.as_str() != "0")
                                .map(|(i, s)| (i, s.clone()))
                                .collect();
                            let b = OrganonBundle::seal(
                                format!("{}_second_law", model.id),
                                tcb_hash.to_string(),
                                CertificatePayload::SecondLawThermoPotential {
                                    n_dynamic: dyn_sp.len(),
                                    irrev_sparse_rxns: irrev_str,
                                    chemical_potential_mu: mu_sparse.clone(),
                                },
                            );
                            verify_bundle_independent(&b)?;
                            bundles.push(b);
                            let mu_bi: Vec<(usize, BigInt)> = mu_sparse
                                .iter()
                                .filter_map(|(i, s)| s.parse::<BigInt>().ok().map(|v| (*i, v)))
                                .collect();
                            lean_files.push((
                                format!("{}_Thermo.lean", safe_model_id),
                                emit_thermo_potential_module(
                                    &model.id,
                                    dyn_sp.len(),
                                    &irrev_int,
                                    &mu_bi,
                                ),
                            ));
                        }
                        FarkasThermoVerdict::FutileCycleDetected {
                            flux_counterexample_v,
                            ..
                        } => {
                            let b = OrganonBundle::seal(
                                format!("{}_futile_cycle", model.id),
                                tcb_hash.to_string(),
                                CertificatePayload::SecondLawFutileCycleCounterexample {
                                    n_dynamic: dyn_sp.len(),
                                    irrev_sparse_rxns: irrev_str,
                                    flux_v: flux_counterexample_v,
                                },
                            );
                            verify_bundle_independent(&b)?;
                            bundles.push(b);
                        }
                    }
                }

                // Thomas / Harary certificate
                let (jac_sp, edges, _) = extract_conservative_interaction_graph(&model);
                let thomas = compute_thomas_witness(jac_sp.len(), &edges);
                if thomas.is_dag {
                    let b = OrganonBundle::seal(
                        format!("{}_thomas_dag", model.id),
                        tcb_hash.to_string(),
                        CertificatePayload::ThomasDag {
                            edges: edges.clone(),
                            scc_rank: thomas.scc_rank.clone(),
                        },
                    );
                    verify_bundle_independent(&b)?;
                    bundles.push(b);
                    lean_files.push((
                        format!("{}_Thomas.lean", safe_model_id),
                        emit_thomas_module(
                            &model.id,
                            &edges,
                            true,
                            true,
                            &thomas.scc_rank,
                            &thomas.harary_color,
                        ),
                    ));
                } else if thomas.no_negative_cycles {
                    let b = OrganonBundle::seal(
                        format!("{}_thomas_no_neg", model.id),
                        tcb_hash.to_string(),
                        CertificatePayload::ThomasNoNegativeCycle {
                            edges: edges.clone(),
                            scc_rank: thomas.scc_rank.clone(),
                            harary_color: thomas.harary_color.clone(),
                        },
                    );
                    verify_bundle_independent(&b)?;
                    bundles.push(b);
                    lean_files.push((
                        format!("{}_Thomas.lean", safe_model_id),
                        emit_thomas_module(
                            &model.id,
                            &edges,
                            false,
                            true,
                            &thomas.scc_rank,
                            &thomas.harary_color,
                        ),
                    ));
                }
            }

            if let Some(cert_out) = args.get("emit_cert_path").and_then(|v| v.as_str()) {
                let json_str = serde_json::to_string_pretty(&bundles)
                    .map_err(|e| format!("JSON error: {}", e))?;
                std::fs::write(cert_out, json_str).map_err(|e| format!("Write error: {}", e))?;
            }
            if let Some(lean_dir) = args.get("emit_lean_dir").and_then(|v| v.as_str()) {
                std::fs::create_dir_all(lean_dir).map_err(|e| format!("Mkdir error: {}", e))?;
                for (fname, content) in &lean_files {
                    std::fs::write(PathBuf::from(lean_dir).join(fname), content)
                        .map_err(|e| format!("Write error: {}", e))?;
                }
            }

            Ok(json!({
                "certificates_verified": bundles.len(),
                "lean_files_generated": lean_files.iter().map(|(n, _)| n).collect::<Vec<_>>(),
                "certificates": bundles.iter().map(|b| json!({
                    "model_id": b.model_id,
                    "content_blake3": b.content_blake3,
                    "schema_version": b.schema_version
                })).collect::<Vec<_>>()
            }))
        }
        "organon_verify_lean" => {
            let req = AgentVerifyRequest {
                task_id: args
                    .get("task_id")
                    .and_then(|v| v.as_str())
                    .unwrap_or("mcp_task")
                    .to_string(),
                locked_spec_module: args
                    .get("locked_spec_module")
                    .and_then(|v| v.as_str())
                    .ok_or("Missing locked_spec_module")?
                    .to_string(),
                locked_target_prop: args
                    .get("locked_target_prop")
                    .and_then(|v| v.as_str())
                    .ok_or("Missing locked_target_prop")?
                    .to_string(),
                candidate_lean: args
                    .get("candidate_lean")
                    .and_then(|v| v.as_str())
                    .ok_or("Missing candidate_lean")?
                    .to_string(),
                candidate_solution_name: args
                    .get("candidate_solution_name")
                    .and_then(|v| v.as_str())
                    .unwrap_or("solution")
                    .to_string(),
                max_heartbeats: {
                    let hb_u64 = args
                        .get("max_heartbeats")
                        .and_then(|v| v.as_u64())
                        .unwrap_or(200_000);
                    let hb = u32::try_from(hb_u64)
                        .map_err(|_| "max_heartbeats exceeds u32 range".to_string())?;
                    if hb == 0 || hb > 10_000_000 {
                        return Err("max_heartbeats must be in 1..=10_000_000".to_string());
                    }
                    hb
                },
            };
            let resp = runtime.verify_candidate(&req);
            serde_json::to_value(resp).map_err(|e| e.to_string())
        }
        "organon_falsify" => {
            let exp_lo = args
                .get("experimental_lo")
                .and_then(|v| v.as_f64())
                .ok_or("Missing experimental_lo")?;
            let exp_hi = args
                .get("experimental_hi")
                .and_then(|v| v.as_f64())
                .ok_or("Missing experimental_hi")?;
            let risk_delta = args
                .get("risk_delta")
                .and_then(|v| v.as_f64())
                .unwrap_or(0.01);
            if !risk_delta.is_finite() || !(0.0..=1.0).contains(&risk_delta) {
                return Err("risk_delta must be finite and in [0.0, 1.0]".to_string());
            }
            let max_mus =
                (args.get("max_mus").and_then(|v| v.as_u64()).unwrap_or(16) as usize).clamp(1, 256);
            let raw_assumps = args
                .get("assumptions")
                .and_then(|v| v.as_array())
                .ok_or("Missing assumptions array")?;

            let mut ids = Vec::new();
            let mut iv_map: BTreeMap<String, Interval> = BTreeMap::new();
            for item in raw_assumps {
                let id = item
                    .get("id")
                    .and_then(|v| v.as_str())
                    .ok_or("Assumption missing id")?
                    .to_string();
                let lo = item
                    .get("lo")
                    .and_then(|v| v.as_f64())
                    .ok_or("Assumption missing lo")?;
                let hi = item
                    .get("hi")
                    .and_then(|v| v.as_f64())
                    .ok_or("Assumption missing hi")?;
                ids.push(id.clone());
                iv_map.insert(id, checked_interval(lo, hi, "assumption")?);
            }
            let exp_iv = checked_interval(exp_lo, exp_hi, "experimental_ci")?;
            // Active subset intersection: an assumption subset is falsified if the intersection
            // of its induced intervals is empty OR disjoint from `exp_iv`.
            let report = compute_scalable_blame(&ids, max_mus, 256, Some(risk_delta), |subset| {
                if subset.is_empty() {
                    return false;
                }
                let mut lo = f64::NEG_INFINITY;
                let mut hi = f64::INFINITY;
                for a in subset {
                    let iv = iv_map[a];
                    lo = lo.max(iv.lo);
                    hi = hi.min(iv.hi);
                }
                lo > hi || hi < exp_iv.lo || exp_iv.hi < lo
            });
            serde_json::to_value(report).map_err(|e| e.to_string())
        }
        "organon_cegis_repair" => {
            let mode = args.get("mode").and_then(|v| v.as_str()).unwrap_or("bio");
            let top_k = args.get("top_k").and_then(|v| v.as_u64()).unwrap_or(5) as usize;
            if mode == "physics" {
                let qs: Vec<PhysicalQuantitySpec> = serde_json::from_value(
                    args.get("quantities")
                        .cloned()
                        .ok_or("Missing quantities for physics CEGIS")?,
                )
                .map_err(|e| format!("Invalid quantities: {}", e))?;
                let target_dim: UnitDim = serde_json::from_value(
                    args.get("target_dim")
                        .cloned()
                        .ok_or("Missing target_dim for physics CEGIS")?,
                )
                .map_err(|e| format!("Invalid target_dim: {}", e))?;
                let residuals: Vec<f64> = serde_json::from_value(
                    args.get("empirical_residuals")
                        .cloned()
                        .ok_or("Missing empirical_residuals")?,
                )
                .map_err(|e| format!("Invalid empirical_residuals: {}", e))?;
                let max_deg = args
                    .get("max_total_degree")
                    .and_then(|v| v.as_i64())
                    .unwrap_or(6) as i8;
                let hyps = synthesize_dimensional_physics_correction(
                    &qs, target_dim, &residuals, max_deg, top_k,
                );
                return Ok(json!({ "mode": "physics", "hypotheses": hyps }));
            }

            let path = args
                .get("sbml_path")
                .and_then(|v| v.as_str())
                .ok_or("Missing sbml_path for bio CEGIS")?;
            let obs = match args.get("observed").and_then(|v| v.as_str()) {
                Some("oscillations") => ObservedPhenomenon::SustainedOscillations,
                Some("bistability") => ObservedPhenomenon::Bistability,
                _ => return Err("observed must be 'oscillations' or 'bistability'".to_string()),
            };
            let xml = std::fs::read_to_string(path).map_err(|e| format!("IO error: {}", e))?;
            let model = parse_sbml(&xml).map_err(|e| format!("SBML error: {}", e))?;
            let (dyn_sp, edges, _) = extract_conservative_interaction_graph(&model);
            let repairs = synthesize_minimal_mechanism_repairs(&dyn_sp, &edges, obs, top_k);
            Ok(json!({
                "mode": "bio",
                "model_id": model.id,
                "observed_phenomenon": format!("{:?}", obs),
                "top_repairs": repairs
            }))
        }
        "organon_oed_design" => {
            let hyps: Vec<String> = serde_json::from_value(
                args.get("hypotheses")
                    .cloned()
                    .ok_or("Missing hypotheses")?,
            )
            .map_err(|e| format!("Invalid hypotheses: {}", e))?;
            let raw_exps = args
                .get("experiments")
                .and_then(|v| v.as_array())
                .ok_or("Missing experiments")?;

            let mut exps = Vec::new();
            let mut pred_table: BTreeMap<(String, String), Interval> = BTreeMap::new();
            for item in raw_exps {
                let eid = item
                    .get("experiment_id")
                    .and_then(|v| v.as_str())
                    .ok_or("Missing experiment_id")?
                    .to_string();
                let desc = item
                    .get("control_description")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string();
                let cost = item.get("lab_cost").and_then(|v| v.as_f64()).unwrap_or(1.0);
                let sigma = item
                    .get("sensor_half_width")
                    .and_then(|v| v.as_f64())
                    .unwrap_or(0.05);
                if !cost.is_finite() || cost < 0.0 {
                    return Err(format!("Invalid lab_cost for experiment '{}'", eid));
                }
                if !sigma.is_finite() || sigma < 0.0 {
                    return Err(format!(
                        "Invalid sensor_half_width for experiment '{}'",
                        eid
                    ));
                }
                if let Some(pmap) = item.get("predictions").and_then(|v| v.as_object()) {
                    for (hid, arr) in pmap {
                        if let Some(pair) = arr.as_array() {
                            if pair.len() == 2 {
                                let lo = pair[0]
                                    .as_f64()
                                    .ok_or("Prediction lo must be a finite number")?;
                                let hi = pair[1]
                                    .as_f64()
                                    .ok_or("Prediction hi must be a finite number")?;
                                pred_table.insert(
                                    (eid.clone(), hid.clone()),
                                    checked_interval(lo, hi, "oed_prediction")?,
                                );
                            }
                        }
                    }
                }
                exps.push(ExperimentCandidate {
                    experiment_id: eid,
                    control_description: desc,
                    lab_cost: cost,
                    sensor_half_width: sigma,
                });
            }
            let plan = design_optimal_falsification_experiment(&hyps, &exps, |h, e| {
                pred_table
                    .get(&(e.experiment_id.clone(), h.to_string()))
                    .copied()
                    .unwrap_or(Interval::point(0.0))
            });
            serde_json::to_value(plan).map_err(|e| e.to_string())
        }
        "organon_mutate_eval" => {
            let path = args
                .get("sbml_path")
                .and_then(|v| v.as_str())
                .ok_or("Missing sbml_path")?;
            let xml = std::fs::read_to_string(path).map_err(|e| format!("IO error: {}", e))?;
            let model = parse_sbml(&xml).map_err(|e| format!("SBML error: {}", e))?;
            let (dyn_sp, _, base_rxns_q) = model.dynamic_sparse_network();
            let (base_rxns_int, _) = scale_sparse_rxns_to_int(&base_rxns_q);
            let base_cons = sparse_left_nullspace_int(dyn_sp.len(), &base_rxns_int);

            let mutants = generate_semantic_mutants(&model);
            let total = mutants.len();
            let mut killed = 0usize;
            let mut survived = Vec::new();
            for (mname, mmodel) in &mutants {
                let (m_sp, _, m_rxns_q) = mmodel.dynamic_sparse_network();
                let (m_rxns_int, _) = scale_sparse_rxns_to_int(&m_rxns_q);
                // Check if all base conservation laws still hold on the mutated stoichiometry
                let all_hold = !base_cons.is_empty()
                    && m_sp.len() == dyn_sp.len()
                    && base_cons.iter().all(|c_sparse| {
                        let c_map: BTreeMap<usize, &BigInt> =
                            c_sparse.iter().map(|(i, v)| (*i, v)).collect();
                        m_rxns_int.iter().all(|rxn| {
                            let dot: BigInt = rxn
                                .iter()
                                .filter_map(|(s, nu)| c_map.get(s).map(|&cs| cs * nu))
                                .sum();
                            dot.is_zero()
                        })
                    });
                if all_hold {
                    survived.push(mname.clone());
                } else {
                    killed += 1;
                }
            }
            Ok(json!({
                "model_id": model.id,
                "base_conservation_laws": base_cons.len(),
                "mutation_killed": killed,
                "mutation_total": total,
                "survived_mutants": survived
            }))
        }
        "organon_verify_cert" => {
            let path = args
                .get("cert_path")
                .and_then(|v| v.as_str())
                .ok_or("Missing cert_path")?;
            let raw = std::fs::read_to_string(path).map_err(|e| format!("IO error: {}", e))?;
            if let Ok(bundle) = serde_json::from_str::<OrganonBundle>(&raw) {
                verify_bundle_independent(&bundle)?;
                Ok(json!({
                    "ok": true,
                    "verified_count": 1,
                    "model_id": bundle.model_id,
                    "content_blake3": bundle.content_blake3
                }))
            } else {
                let bundles: Vec<OrganonBundle> =
                    serde_json::from_str(&raw).map_err(|e| format!("JSON error: {}", e))?;
                for b in &bundles {
                    verify_bundle_independent(b)?;
                }
                Ok(json!({
                    "ok": true,
                    "verified_count": bundles.len(),
                    "blake3_hashes": bundles.iter().map(|b| &b.content_blake3).collect::<Vec<_>>()
                }))
            }
        }
        "organon_certify_ode" => {
            let model_id = args
                .get("model_id")
                .and_then(|v| v.as_str())
                .unwrap_or("picard_ode")
                .to_string();
            let y0_json = args
                .get("y0")
                .and_then(|v| v.as_array())
                .ok_or("Missing y0 array")?;
            let step_h_str = args
                .get("step_h")
                .and_then(|v| v.as_str())
                .ok_or("Missing step_h string")?;
            let steps = args.get("steps").and_then(|v| v.as_u64()).unwrap_or(10);
            if steps == 0 || steps > 5_000 {
                return Err("steps must be in 1..=5000".to_string());
            }
            let steps = steps as usize;
            let grid_den = args
                .get("grid_den")
                .and_then(|v| v.as_u64())
                .unwrap_or(10_000);
            if grid_den == 0 {
                return Err("grid_den must be > 0".to_string());
            }
            let order = args.get("order").and_then(|v| v.as_u64()).unwrap_or(1);
            if order != 1 && order != 2 {
                return Err(format!(
                    "Unsupported Picard order {}; expected 1 or 2",
                    order
                ));
            }
            let order = order as u8;

            let mut y0 = Vec::with_capacity(y0_json.len());
            for iv in y0_json {
                let pair = iv.as_array().ok_or("Each y0 entry must be [lo, hi]")?;
                if pair.len() != 2 {
                    return Err("Each y0 entry must be [lo, hi]".to_string());
                }
                let lo = parse_decimal_exact(pair[0].as_str().ok_or("lo must be str")?)
                    .map_err(|e| e.to_string())?;
                let hi = parse_decimal_exact(pair[1].as_str().ok_or("hi must be str")?)
                    .map_err(|e| e.to_string())?;
                if lo > hi {
                    return Err(format!("Inverted rational interval [{}, {}] in y0", lo, hi));
                }
                y0.push(RationalInterval::new(lo, hi));
            }
            let h = parse_decimal_exact(step_h_str).map_err(|e| e.to_string())?;
            let fmt_iv = |iv: &RationalInterval| CertIntervalQ {
                lo: format!("{}/{}", iv.lo.numer(), iv.lo.denom()),
                hi: format!("{}/{}", iv.hi.numer(), iv.hi.denom()),
            };

            let (traj, bundle, lean_src) = if let Some(expr_val) = args.get("expr_rhs") {
                let cert_exprs: Vec<CertExprQ> = serde_json::from_value(expr_val.clone())
                    .map_err(|e| format!("Invalid expr_rhs: {}", e))?;
                let parsed_exprs: Result<Vec<_>, String> =
                    cert_exprs.iter().map(parse_expr_q).collect();
                let parsed_exprs = parsed_exprs?;
                let traj = integrate_coupled_expr_picard(
                    &parsed_exprs,
                    &y0,
                    &h,
                    steps,
                    &BigInt::from(grid_den),
                )?;
                let cert_steps: Vec<CertPicardStep> = traj
                    .iter()
                    .map(|st| CertPicardStep {
                        y_start: st.y_start.iter().map(fmt_iv).collect(),
                        apriori_box: st.apriori_box.iter().map(fmt_iv).collect(),
                        y_end: st.y_end.iter().map(fmt_iv).collect(),
                        h: format!("{}/{}", st.h.numer(), st.h.denom()),
                    })
                    .collect();
                let bundle = OrganonBundle::seal(
                    model_id.clone(),
                    runtime.tcb_hash.clone(),
                    CertificatePayload::CoupledExprPicardODE {
                        rhs: cert_exprs,
                        steps: cert_steps,
                    },
                );
                let lean_src = emit_expr_picard_trajectory_module(&model_id, &parsed_exprs, &traj);
                (traj, bundle, lean_src)
            } else {
                let rhs_json = args
                    .get("rhs")
                    .and_then(|v| v.as_array())
                    .ok_or("Missing rhs or expr_rhs array")?;
                let mut rhs: Vec<PolyQ> = Vec::with_capacity(rhs_json.len());
                let mut rhs_cert: Vec<CertPolyQ> = Vec::with_capacity(rhs_json.len());
                for eq in rhs_json {
                    let terms_arr = eq.as_array().ok_or("Each rhs equation must be an array")?;
                    let mut poly = Vec::new();
                    let mut poly_c = Vec::new();
                    for t in terms_arr {
                        let pair = t
                            .as_array()
                            .ok_or("Each term must be [monomial, coeff_str]")?;
                        if pair.len() != 2 {
                            return Err("Each term must be [monomial, coeff_str]".to_string());
                        }
                        let mut mono = Vec::new();
                        for f in pair[0].as_array().ok_or("Monomial must be array")? {
                            let fa = f.as_array().ok_or("Monomial factor must be [var, exp]")?;
                            if fa.len() != 2 {
                                return Err("Monomial factor must be [var, exp]".to_string());
                            }
                            let v = fa[0].as_u64().ok_or("var index must be uint")? as usize;
                            let e = fa[1].as_u64().ok_or("exp must be uint")? as u32;
                            mono.push((v, e));
                        }
                        let c_str = pair[1]
                            .as_str()
                            .ok_or("coeff must be exact rational string")?;
                        let c_rat = parse_decimal_exact(c_str).map_err(|e| e.to_string())?;
                        poly.push((mono.clone(), c_rat));
                        poly_c.push((mono, c_str.to_string()));
                    }
                    rhs.push(poly);
                    rhs_cert.push(poly_c);
                }

                let traj = if order == 2 {
                    integrate_coupled_picard_order2(&rhs, &y0, &h, steps, &BigInt::from(grid_den))?
                } else {
                    integrate_coupled_picard(&rhs, &y0, &h, steps, &BigInt::from(grid_den))?
                };
                let cert_steps: Vec<CertPicardStep> = traj
                    .iter()
                    .map(|st| CertPicardStep {
                        y_start: st.y_start.iter().map(fmt_iv).collect(),
                        apriori_box: st.apriori_box.iter().map(fmt_iv).collect(),
                        y_end: st.y_end.iter().map(fmt_iv).collect(),
                        h: format!("{}/{}", st.h.numer(), st.h.denom()),
                    })
                    .collect();
                let payload = if order == 2 {
                    CertificatePayload::CoupledPicardOrder2ODE {
                        rhs: rhs_cert,
                        steps: cert_steps,
                    }
                } else {
                    CertificatePayload::CoupledPicardODE {
                        rhs: rhs_cert,
                        steps: cert_steps,
                    }
                };
                let bundle =
                    OrganonBundle::seal(model_id.clone(), runtime.tcb_hash.clone(), payload);
                let lean_src = if order == 2 {
                    emit_picard2_trajectory_module(&model_id, &rhs, &traj)
                } else {
                    emit_picard_trajectory_module(&model_id, &rhs, &traj)
                };
                (traj, bundle, lean_src)
            };

            verify_bundle_independent(&bundle)?;

            if let Some(cp) = args.get("emit_cert_path").and_then(|v| v.as_str()) {
                let raw = serde_json::to_string_pretty(&bundle).map_err(|e| e.to_string())?;
                std::fs::write(cp, raw).map_err(|e| e.to_string())?;
            }
            if let Some(lp) = args.get("emit_lean_path").and_then(|v| v.as_str()) {
                std::fs::write(lp, lean_src).map_err(|e| e.to_string())?;
            }

            let final_box: Vec<[f64; 2]> = traj
                .last()
                .map(|st| {
                    st.y_end
                        .iter()
                        .map(|iv| [rat_to_f64_lossy(&iv.lo), rat_to_f64_lossy(&iv.hi)])
                        .collect()
                })
                .unwrap_or_default();

            Ok(json!({
                "model_id": model_id,
                "order": order,
                "steps_certified": traj.len(),
                "final_box_approx": final_box,
                "content_blake3": bundle.content_blake3,
                "microchecker_verified": true
            }))
        }
        "organon_certify_sos" => {
            let model_id = args
                .get("model_id")
                .and_then(|v| v.as_str())
                .unwrap_or("sos_cert")
                .to_string();
            let mode = args
                .get("mode")
                .and_then(|v| v.as_str())
                .unwrap_or("direct");
            let max_iters = (args
                .get("max_iters")
                .and_then(|v| v.as_u64())
                .unwrap_or(1500) as usize)
                .clamp(1, 50_000);

            let parse_poly_rat = |val: &Value| -> Result<PolyRat, String> {
                let mut out = Vec::new();
                for t in val.as_array().ok_or("poly must be array")? {
                    let pair = t.as_array().ok_or("term must be [mono, coeff_str]")?;
                    if pair.len() != 2 {
                        return Err("term must be [mono, coeff_str]".to_string());
                    }
                    let mut mono = Vec::new();
                    for f in pair[0].as_array().ok_or("mono must be array")? {
                        let fa = f.as_array().ok_or("factor must be [var, exp]")?;
                        if fa.len() != 2 {
                            return Err("factor must be [var, exp]".to_string());
                        }
                        mono.push((
                            fa[0].as_u64().ok_or("var uint")? as usize,
                            fa[1].as_u64().ok_or("exp uint")? as u32,
                        ));
                    }
                    let c = parse_decimal_exact(pair[1].as_str().ok_or("coeff str")?)
                        .map_err(|e| e.to_string())?;
                    out.push((mono, c));
                }
                Ok(out)
            };

            let target_int: PolyInt = match mode {
                "lyapunov" => {
                    let mut rhs = Vec::new();
                    for eq in args
                        .get("rhs")
                        .and_then(|v| v.as_array())
                        .ok_or("Missing rhs for lyapunov mode")?
                    {
                        rhs.push(parse_poly_rat(eq)?);
                    }
                    let v_poly = parse_poly_rat(args.get("v_poly").ok_or("Missing v_poly")?)?;
                    let mut target_r = neg_lyapunov_derivative_rat(&rhs, &v_poly);
                    if let Some(off_s) = args.get("offset_c").and_then(|v| v.as_str()) {
                        let off = parse_decimal_exact(off_s).map_err(|e| e.to_string())?;
                        target_r = add_scaled_poly_rat(
                            &target_r,
                            &off,
                            &[(
                                vec![],
                                num_rational::BigRational::from_integer(BigInt::from(1)),
                            )],
                        );
                    }
                    poly_rat_to_int(&target_r).0
                }
                "cbf" => {
                    let mut rhs = Vec::new();
                    for eq in args
                        .get("rhs")
                        .and_then(|v| v.as_array())
                        .ok_or("Missing rhs for cbf mode")?
                    {
                        rhs.push(parse_poly_rat(eq)?);
                    }
                    let h_poly = parse_poly_rat(args.get("h_poly").ok_or("Missing h_poly")?)?;
                    let alpha = parse_decimal_exact(
                        args.get("alpha").and_then(|v| v.as_str()).unwrap_or("1"),
                    )
                    .map_err(|e| e.to_string())?;
                    let cbf_r = cbf_safety_poly_rat(&rhs, &h_poly, &alpha);
                    poly_rat_to_int(&cbf_r).0
                }
                _ => {
                    let t_r = parse_poly_rat(args.get("target").ok_or("Missing target poly")?)?;
                    poly_rat_to_int(&t_r).0
                }
            };

            let res = if let Some(ac) = args.get("auto_constraint") {
                let g_r = parse_poly_rat(ac)?;
                let (g_int, _) = poly_rat_to_int(&g_r);
                synthesize_auto_s_procedure_sos(
                    &model_id,
                    &target_int,
                    &g_int,
                    &runtime.tcb_hash,
                    max_iters,
                )?
            } else if let Some(cs) = args.get("constraints").and_then(|v| v.as_array()) {
                let mut pairs: Vec<(PolyInt, BigInt)> = Vec::new();
                for item in cs {
                    let g_r = parse_poly_rat(item.get("poly").ok_or("constraint missing poly")?)?;
                    let (g_int, _) = poly_rat_to_int(&g_r);
                    let lam: BigInt = item
                        .get("multiplier")
                        .and_then(|v| v.as_str())
                        .unwrap_or("1")
                        .parse()
                        .map_err(|_| "Invalid integer multiplier".to_string())?;
                    pairs.push((g_int, lam));
                }
                synthesize_s_procedure_sos(
                    &model_id,
                    &target_int,
                    &pairs,
                    &runtime.tcb_hash,
                    max_iters,
                )?
            } else {
                synthesize_global_sos(&model_id, &target_int, &runtime.tcb_hash, max_iters)?
            };

            if let Some(cp) = args.get("emit_cert_path").and_then(|v| v.as_str()) {
                let raw = serde_json::to_string_pretty(&res.bundle).map_err(|e| e.to_string())?;
                std::fs::write(cp, raw).map_err(|e| e.to_string())?;
            }
            if let Some(lp) = args.get("emit_lean_path").and_then(|v| v.as_str()) {
                std::fs::write(lp, &res.lean_source).map_err(|e| e.to_string())?;
            }

            Ok(json!({
                "model_id": res.model_id,
                "mode": mode,
                "positive_scale": res.positive_scale,
                "gram_dim": res.gram_dim,
                "sos_terms_count": res.sos_terms_count,
                "dykstra_iters": res.dykstra_iters,
                "content_blake3": res.bundle.content_blake3,
                "microchecker_verified": true
            }))
        }
        other => Err(format!("Unknown MCP tool: {}", other)),
    }
}

fn discover_lean_dir() -> PathBuf {
    if let Ok(v) = std::env::var("ORGANON_LEAN_DIR") {
        return PathBuf::from(v);
    }
    // Walk up from current working directory and executable directory to locate `lean/lakefile.toml` or `lean/lakefile.lean`
    let mut roots = Vec::new();
    if let Ok(cwd) = std::env::current_dir() {
        roots.push(cwd);
    }
    if let Ok(exe) = std::env::current_exe() {
        if let Some(p) = exe.parent() {
            roots.push(p.to_path_buf());
        }
    }
    for root in roots {
        let mut cur = Some(root.as_path());
        while let Some(dir) = cur {
            let candidate = dir.join("lean");
            if candidate.join("lakefile.toml").is_file()
                || candidate.join("lakefile.lean").is_file()
            {
                return candidate;
            }
            cur = dir.parent();
        }
    }
    PathBuf::from("lean")
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.iter().any(|a| a == "-h" || a == "--help") {
        eprintln!(
            "organon-mcp {} — Organon JSON-RPC 2.0 MCP Server (stdio)\n\n\
             Optional environment variables (auto-discovered from repo root when omitted):\n\
             \x20 ORGANON_LEAN_DIR    Path to Organon Lean 4 workspace (default: auto-discovered `lean/`)\n\
             \x20 ORGANON_DAEMON_BIN  Path to `organon-daemon` binary (default: <ORGANON_LEAN_DIR>/.lake/build/bin/organon-daemon)\n\
             \x20 ORGANON_TCB_HASH    TCB digest pinned into emitted .orgnc certificates\n",
            env!("CARGO_PKG_VERSION")
        );
        return;
    }
    if args.iter().any(|a| a == "-V" || a == "--version") {
        println!("organon-mcp {}", env!("CARGO_PKG_VERSION"));
        return;
    }

    let lean_dir = discover_lean_dir();
    let repo_root = lean_dir
        .parent()
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."));
    let daemon_bin = std::env::var("ORGANON_DAEMON_BIN")
        .map(PathBuf::from)
        .unwrap_or_else(|_| lean_dir.join(".lake/build/bin/organon-daemon"));
    let tcb_hash = std::env::var("ORGANON_TCB_HASH")
        .unwrap_or_else(|_| format!("organon-kernel-{}", env!("CARGO_PKG_VERSION")));
    let runtime = OrganonAgentRuntime::new(lean_dir, daemon_bin, tcb_hash);

    let stdin = io::stdin();
    let mut reader = stdin.lock();
    let mut stdout = io::stdout();

    loop {
        let mut raw_bytes = Vec::new();
        let n_read = match (&mut reader)
            .take((MAX_RPC_LINE_BYTES + 1) as u64)
            .read_until(b'\n', &mut raw_bytes)
        {
            Ok(0) => break,
            Ok(n) => n,
            Err(_) => break,
        };
        if n_read > MAX_RPC_LINE_BYTES {
            // Drain remainder of oversized line with ZERO heap allocation so framing stays synchronized
            if !raw_bytes.ends_with(b"\n") {
                loop {
                    let avail = match reader.fill_buf() {
                        Ok([]) | Err(_) => break,
                        Ok(buf) => buf,
                    };
                    if let Some(nl_pos) = avail.iter().position(|&b| b == b'\n') {
                        reader.consume(nl_pos + 1);
                        break;
                    }
                    let len = avail.len();
                    reader.consume(len);
                }
            }
            let err_resp = JsonRpcResp {
                jsonrpc: "2.0",
                id: Value::Null,
                result: None,
                error: Some(json!({
                    "code": -32600,
                    "message": format!("Request exceeded maximum RPC frame size ({} bytes)", MAX_RPC_LINE_BYTES)
                })),
            };
            if let Ok(s) = serde_json::to_string(&err_resp) {
                let _ = writeln!(stdout, "{}", s);
                let _ = stdout.flush();
            }
            continue;
        }
        let line = match String::from_utf8(raw_bytes) {
            Ok(s) => s,
            Err(_) => {
                let err_resp = JsonRpcResp {
                    jsonrpc: "2.0",
                    id: Value::Null,
                    result: None,
                    error: Some(
                        json!({ "code": -32700, "message": "Invalid UTF-8 in JSON-RPC request" }),
                    ),
                };
                if let Ok(s) = serde_json::to_string(&err_resp) {
                    let _ = writeln!(stdout, "{}", s);
                    let _ = stdout.flush();
                }
                continue;
            }
        };
        if line.trim().is_empty() {
            continue;
        }
        let req = match serde_json::from_str::<JsonRpcReq>(&line) {
            Ok(r) => r,
            Err(e) => {
                let err_resp = JsonRpcResp {
                    jsonrpc: "2.0",
                    id: Value::Null,
                    result: None,
                    error: Some(
                        json!({ "code": -32700, "message": format!("Parse error: {}", e) }),
                    ),
                };
                if let Ok(s) = serde_json::to_string(&err_resp) {
                    let _ = writeln!(stdout, "{}", s);
                    let _ = stdout.flush();
                }
                continue;
            }
        };
        let Some(id) = req.id else {
            continue; // JSON-RPC notification (no response expected)
        };

        let resp = match req.method.as_str() {
            "initialize" => JsonRpcResp {
                jsonrpc: "2.0",
                id,
                result: Some(json!({
                    "protocolVersion": "2024-11-05",
                    "serverInfo": { "name": "organon-mcp", "version": env!("CARGO_PKG_VERSION") },
                    "capabilities": {
                        "tools": {},
                        "resources": {},
                        "prompts": {}
                    }
                })),
                error: None,
            },
            "ping" => JsonRpcResp {
                jsonrpc: "2.0",
                id,
                result: Some(json!({})),
                error: None,
            },
            "tools/list" => JsonRpcResp {
                jsonrpc: "2.0",
                id,
                result: Some(tool_manifest()),
                error: None,
            },
            "resources/list" => JsonRpcResp {
                jsonrpc: "2.0",
                id,
                result: Some(resource_manifest()),
                error: None,
            },
            "resources/read" => {
                let uri = req.params.get("uri").and_then(|v| v.as_str()).unwrap_or("");
                match read_resource(uri, &repo_root) {
                    Ok(payload) => JsonRpcResp {
                        jsonrpc: "2.0",
                        id,
                        result: Some(payload),
                        error: None,
                    },
                    Err(msg) => JsonRpcResp {
                        jsonrpc: "2.0",
                        id,
                        result: None,
                        error: Some(json!({ "code": -32602, "message": msg })),
                    },
                }
            }
            "prompts/list" => JsonRpcResp {
                jsonrpc: "2.0",
                id,
                result: Some(prompt_manifest()),
                error: None,
            },
            "prompts/get" => {
                let name = req
                    .params
                    .get("name")
                    .and_then(|v| v.as_str())
                    .unwrap_or("");
                let pargs = req.params.get("arguments").cloned().unwrap_or(json!({}));
                match get_prompt(name, &pargs) {
                    Ok(payload) => JsonRpcResp {
                        jsonrpc: "2.0",
                        id,
                        result: Some(payload),
                        error: None,
                    },
                    Err(msg) => JsonRpcResp {
                        jsonrpc: "2.0",
                        id,
                        result: None,
                        error: Some(json!({ "code": -32602, "message": msg })),
                    },
                }
            }
            "tools/call" => {
                let tool_name = req
                    .params
                    .get("name")
                    .and_then(|v| v.as_str())
                    .unwrap_or("");
                let tool_args = req.params.get("arguments").cloned().unwrap_or(json!({}));
                match dispatch_tool(tool_name, &tool_args, &runtime) {
                    Ok(payload) => JsonRpcResp {
                        jsonrpc: "2.0",
                        id,
                        result: Some(json!({
                            "content": [{ "type": "text", "text": payload.to_string() }]
                        })),
                        error: None,
                    },
                    Err(msg) => JsonRpcResp {
                        jsonrpc: "2.0",
                        id,
                        result: Some(json!({
                            "isError": true,
                            "content": [{ "type": "text", "text": msg }]
                        })),
                        error: None,
                    },
                }
            }
            _ => JsonRpcResp {
                jsonrpc: "2.0",
                id,
                result: None,
                error: Some(json!({ "code": -32601, "message": "Method not found" })),
            },
        };
        if let Ok(line) = serde_json::to_string(&resp) {
            let _ = writeln!(stdout, "{}", line);
        }
        let _ = stdout.flush();
    }
}
