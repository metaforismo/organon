//! Agent-Native Organon MCP Server (JSON-RPC 2.0 over stdio, protocol `2024-11-05`).
//! Exposes 8 atomic, token-budgeted, idempotent tools designed for autonomous AI research agents
//! (Claude Code, Codex, Gemini CLI, and frontier RLVR pipelines).

use num_bigint::BigInt;
use num_traits::Zero;
use organon_cegis::{
    physics_cegis::{synthesize_dimensional_physics_correction, PhysicalQuantitySpec},
    synthesize_minimal_mechanism_repairs, ObservedPhenomenon,
};
use organon_cert::{verify_bundle_independent, CertificatePayload, OrganonBundle};
use organon_certgen::{
    emit_sparse_crnt_module, emit_thermo_potential_module, emit_thomas_module,
    scale_sparse_rxns_to_int, sparse_left_nullspace_int,
};
use organon_dsl::{compile_orgn, parse_orgn};
use organon_eval::{generate_semantic_mutants, AgentVerifyRequest, OrganonAgentRuntime};
use organon_falsify::compute_scalable_blame;
use organon_ir::UnitDim;
use organon_numerics::Interval;
use organon_oed::{design_optimal_falsification_experiment, ExperimentCandidate};
use organon_sbml::parse_sbml;
use organon_sym::{
    audit_boundary_positivity, compute_thomas_witness,
    jacobian_dim::{audit_model_dimensions, extract_conservative_interaction_graph},
};
use organon_thermo::{audit_model_second_law, FarkasThermoVerdict};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead, Write};
use std::path::PathBuf;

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
            }
        ]
    })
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
                if !cons_basis.is_empty() {
                    let lean_crnt = emit_sparse_crnt_module(
                        &model.id,
                        dyn_sp.len(),
                        &sparse_rxns_int,
                        &cons_basis,
                    );
                    lean_files.push((format!("{}_CRNT.lean", model.id), lean_crnt));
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
                                format!("{}_Thermo.lean", model.id),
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
                        format!("{}_Thomas.lean", model.id),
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
                        format!("{}_Thomas.lean", model.id),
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
                max_heartbeats: args
                    .get("max_heartbeats")
                    .and_then(|v| v.as_u64())
                    .unwrap_or(200_000) as u32,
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
            let max_mus = args.get("max_mus").and_then(|v| v.as_u64()).unwrap_or(16) as usize;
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
                iv_map.insert(id, Interval::new(lo, hi));
            }
            let exp_iv = Interval::new(exp_lo, exp_hi);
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
                if let Some(pmap) = item.get("predictions").and_then(|v| v.as_object()) {
                    for (hid, arr) in pmap {
                        if let Some(pair) = arr.as_array() {
                            if pair.len() == 2 {
                                let lo = pair[0].as_f64().unwrap_or(0.0);
                                let hi = pair[1].as_f64().unwrap_or(0.0);
                                pred_table
                                    .insert((eid.clone(), hid.clone()), Interval::new(lo, hi));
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
        other => Err(format!("Unknown MCP tool: {}", other)),
    }
}

fn main() {
    let lean_dir = std::env::var("ORGANON_LEAN_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| PathBuf::from("lean"));
    let daemon_bin = std::env::var("ORGANON_DAEMON_BIN")
        .map(PathBuf::from)
        .unwrap_or_else(|_| lean_dir.join(".lake/build/bin/organon-daemon"));
    let tcb_hash =
        std::env::var("ORGANON_TCB_HASH").unwrap_or_else(|_| "organon-kernel-0.8".to_string());
    let runtime = OrganonAgentRuntime::new(lean_dir, daemon_bin, tcb_hash);

    let stdin = io::stdin();
    let mut stdout = io::stdout();

    for line in stdin.lock().lines().map_while(Result::ok) {
        if line.trim().is_empty() {
            continue;
        }
        let Ok(req) = serde_json::from_str::<JsonRpcReq>(&line) else {
            continue;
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
                    "serverInfo": { "name": "organon-mcp", "version": "0.8.0" },
                    "capabilities": { "tools": {} }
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
                        result: None,
                        error: Some(json!({ "code": -32602, "message": msg })),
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
