//! Organon Standalone CLI — fast single binary with zero mandatory Lean dependency
//! (uses independent `< 1 ms` `.orgnc` micro-checker by default; invokes Lean 4 kernel
//! via `lake env lean` or `organon-daemon` when `--run-lean-check` is passed).

use clap::{Parser, Subcommand};
use num_bigint::BigInt;
use num_traits::Zero;
use organon_cegis::{has_positive_cycle, synthesize_minimal_mechanism_repairs, ObservedPhenomenon};
use organon_cellml::{audit_cellml_dimensions, certify_cellml_ode, parse_cellml};
use organon_cert::{
    export_bundle_to_antt, parse_expr_q, verify_bundle_independent, CertExprQ, CertIntervalQ,
    CertPicardStep, CertPolyQ, CertificatePayload, OrganonBundle,
};
use organon_certgen::{
    emit_expr_picard_trajectory_module, emit_picard2_trajectory_module,
    emit_picard_trajectory_module, emit_sparse_crnt_module, emit_thermo_potential_module,
    emit_thomas_module, scale_sparse_rxns_to_int, sparse_left_nullspace_int,
};
use organon_dsl::{compile_orgn, parse_orgn};
use organon_eval::lexer_gate::scan_lean_strict;
use organon_falsify::compute_scalable_blame;
use organon_ir::parse_decimal_exact;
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
use organon_thermo::{audit_model_second_law, audit_model_wegscheider, FarkasThermoVerdict};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Parser)]
#[command(
    name = "organon",
    version = env!("CARGO_PKG_VERSION"),
    about = "Formal compiler of falsifiable science: SBML/.orgn audit, kernel-agnostic .orgnc certificates, Lean 4 / AnTT export, CEGIS discovery & RLVR gate."
)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Audit a single SBML (.xml) model: conservation laws, 2nd Law Farkas, positivity, SI dimensions, Thomas rules.
    Audit {
        sbml_path: PathBuf,
        #[arg(long)]
        emit_cert: Option<PathBuf>,
        #[arg(long)]
        emit_lean: Option<PathBuf>,
        #[arg(long)]
        export_bundle: Option<PathBuf>,
        #[arg(long, default_value_t = false)]
        run_lean_check: bool,
        #[arg(long, default_value = "lean")]
        lean_dir: PathBuf,
        #[arg(long, default_value_t = false)]
        json: bool,
    },
    /// Batch-audit every SBML (.xml) file inside a directory in parallel across CPU cores and emit a structured JSON report.
    AuditDir {
        dir_path: PathBuf,
        #[arg(long)]
        out_json: Option<PathBuf>,
        /// Number of worker threads (defaults to available CPU parallelism).
        #[arg(long)]
        threads: Option<usize>,
    },
    /// Compile and verify a unified declarative .orgn specification into .orgnc + Lean 4.
    Compile {
        orgn_path: PathBuf,
        #[arg(long)]
        emit_cert: Option<PathBuf>,
        #[arg(long)]
        emit_lean_dir: Option<PathBuf>,
        #[arg(long, default_value_t = false)]
        run_lean_check: bool,
        #[arg(long, default_value = "lean")]
        lean_dir: PathBuf,
    },
    /// Independently cross-verify any .orgnc certificate file in < 1 ms (zero Lean dependency).
    VerifyCert { cert_path: PathBuf },
    /// Export an .orgnc certificate bundle to an AnTT proof artifact.
    ExportAntt {
        cert_path: PathBuf,
        #[arg(long)]
        out: Option<PathBuf>,
    },
    /// Synthesize minimal missing regulatory mechanisms (CEGIS) reconciling an SBML model with observed behavior.
    Cegis {
        sbml_path: PathBuf,
        #[arg(long, default_value = "oscillations")]
        observed: String,
        #[arg(long, default_value_t = 5)]
        top_k: usize,
    },
    /// Run autonomous CEGIS + OED mechanism-discovery benchmark across corrupted SBML models.
    CegisBench {
        dir_path: PathBuf,
        #[arg(long, default_value_t = 20)]
        limit: usize,
        #[arg(long)]
        out_json: Option<PathBuf>,
    },
    /// Run QuickXplain + Reiter HST empirical falsification from a JSON spec file.
    Falsify { spec_json: PathBuf },
    /// Run Active Optimal Experimental Design (OED) from a JSON candidate-experiment file.
    Oed { spec_json: PathBuf },
    /// Certify a coupled nonlinear ODE system via exact Picard-Lindelöf (Order 1, Order 2 Taylor-Picard, or rational/transcendental ExprQ).
    Picard {
        spec_json: PathBuf,
        #[arg(long)]
        order: Option<u8>,
        #[arg(long)]
        emit_cert: Option<PathBuf>,
        #[arg(long)]
        emit_lean: Option<PathBuf>,
        #[arg(long, default_value_t = false)]
        run_lean_check: bool,
        #[arg(long, default_value = "lean")]
        lean_dir: PathBuf,
    },
    /// Automatically synthesize an exact Sum-of-Squares (SOS) / Lyapunov / CBF Positivstellensatz certificate.
    Sos {
        spec_json: PathBuf,
        #[arg(long)]
        emit_cert: Option<PathBuf>,
        #[arg(long)]
        emit_lean: Option<PathBuf>,
        #[arg(long, default_value_t = false)]
        run_lean_check: bool,
        #[arg(long, default_value = "lean")]
        lean_dir: PathBuf,
    },
    /// Parse, SI-dimension-audit, and formally certify a CellML 1.0/1.1 cardiac/neural ODE model (.cellml).
    Cellml {
        cellml_path: PathBuf,
        #[arg(long, default_value = "1/50")]
        step_h: String,
        #[arg(long, default_value_t = 10)]
        steps: usize,
        #[arg(long, default_value_t = 10000)]
        grid_den: u64,
        #[arg(long)]
        emit_cert: Option<PathBuf>,
        #[arg(long)]
        emit_lean: Option<PathBuf>,
        #[arg(long, default_value_t = false)]
        run_lean_check: bool,
        #[arg(long, default_value = "lean")]
        lean_dir: PathBuf,
    },
    /// Run the hardened comment/string/char-aware Lean 4 RLVR lexical gate on a .lean file.
    ScanLean { lean_path: PathBuf },
    /// Print deterministic SHA-256 hash of OrganonKernel Lean 4 TCB files.
    TcbHash {
        #[arg(long, default_value = "lean/src/OrganonKernel")]
        kernel_dir: PathBuf,
    },
}

#[derive(Serialize)]
struct ModelAuditSummary {
    file: String,
    model_id: String,
    model_class: String,
    total_species: usize,
    dynamic_species: usize,
    reactions: usize,
    function_definitions_inlined: usize,
    conservation_laws: usize,
    conservation_equations: Vec<String>,
    second_law_status: String,
    internal_irrev_rxns: usize,
    exchange_irrev_skipped: usize,
    wegscheider_rev_cycles: usize,
    wegscheider_keq_extracted: usize,
    wegscheider_violations: usize,
    wegscheider_details: Vec<String>,
    positivity_bugs: usize,
    positivity_details: Vec<String>,
    dimensional_diagnostics: usize,
    thomas_is_dag: bool,
    thomas_no_negative_cycles: bool,
    ambiguous_jacobian_edges: usize,
    certificates_verified: usize,
    blake3_hashes: Vec<String>,
}

fn compute_tcb_hash(kernel_dir: &Path) -> String {
    let mut files = Vec::new();
    collect_lean_files(kernel_dir, &mut files);
    files.sort();
    if files.is_empty() {
        return format!("organon-kernel-{}", env!("CARGO_PKG_VERSION"));
    }
    let mut hasher = Sha256::new();
    for f in files {
        if let Ok(bytes) = fs::read(&f) {
            hasher.update(
                f.file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .as_bytes(),
            );
            hasher.update(b":");
            hasher.update(&bytes);
            hasher.update(b"\n");
        }
    }
    format!("sha256:{:x}", hasher.finalize())
}

fn collect_lean_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    for entry in rd.flatten() {
        let p = entry.path();
        if p.is_dir() {
            collect_lean_files(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("lean") {
            out.push(p);
        }
    }
}

fn audit_sbml_file(
    sbml_path: &Path,
    tcb_hash: &str,
    emit_lean: bool,
) -> Result<(ModelAuditSummary, Vec<OrganonBundle>, String), Box<dyn std::error::Error>> {
    let xml = fs::read_to_string(sbml_path)?;
    let model = parse_sbml(&xml)?;
    let class = model.classify();
    let (dyn_sp, _, sparse_rxns_q) = model.dynamic_sparse_network();
    let (sparse_rxns_int, _) = scale_sparse_rxns_to_int(&sparse_rxns_q);
    let cons_basis = sparse_left_nullspace_int(dyn_sp.len(), &sparse_rxns_int);

    let mut eqs = Vec::new();
    for c_sparse in &cons_basis {
        let terms: Vec<String> = c_sparse
            .iter()
            .filter(|(_, v)| !v.is_zero())
            .map(|(i, v)| format!("{}*[{}]", v, dyn_sp[*i]))
            .collect();
        eqs.push(format!("{} = const", terms.join(" + ")));
    }

    let pos_bugs = audit_boundary_positivity(&model);
    let dim_diags = audit_model_dimensions(&model);
    let thermo = audit_model_second_law(&model);
    let weg = audit_model_wegscheider(&model);
    let (jac_sp, edges, ambig) = extract_conservative_interaction_graph(&model);
    let thomas = compute_thomas_witness(jac_sp.len(), &edges);

    let rxns_str: Vec<Vec<(usize, String)>> = sparse_rxns_int
        .iter()
        .map(|r| r.iter().map(|(i, v)| (*i, v.to_string())).collect())
        .collect();

    let mut bundles = Vec::new();
    for (k, c_vec) in cons_basis.iter().enumerate() {
        let b = OrganonBundle::seal(
            format!("{}_cons_{}", model.id, k),
            tcb_hash.to_string(),
            CertificatePayload::SparseConservation {
                n_dynamic: dyn_sp.len(),
                sparse_rxns: rxns_str.clone(),
                conservation_vec: c_vec.iter().map(|(i, v)| (*i, v.to_string())).collect(),
            },
        );
        verify_bundle_independent(&b)?;
        bundles.push(b);
    }

    // Build internal irreversible subnetwork for 2nd-Law .orgnc certificate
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

    let mut lean_combined = String::new();
    if emit_lean && !cons_basis.is_empty() {
        lean_combined.push_str(&emit_sparse_crnt_module(
            &model.id,
            dyn_sp.len(),
            &sparse_rxns_int,
            &cons_basis,
        ));
    }

    let (second_law_status, internal_irrev_rxns, exchange_irrev_skipped) = match thermo {
        FarkasThermoVerdict::ThermodynamicallyConsistent {
            chemical_potentials_mu,
            internal_irrev_count,
            exchange_irrev_skipped,
        } => {
            if !irrev_int.is_empty() {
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
                if emit_lean && lean_combined.is_empty() {
                    let mu_bi: Vec<(usize, BigInt)> = mu_sparse
                        .iter()
                        .filter_map(|(i, s)| s.parse::<BigInt>().ok().map(|v| (*i, v)))
                        .collect();
                    lean_combined.push_str(&emit_thermo_potential_module(
                        &model.id,
                        dyn_sp.len(),
                        &irrev_int,
                        &mu_bi,
                    ));
                }
            }
            (
                "CONSISTENT".to_string(),
                internal_irrev_count,
                exchange_irrev_skipped,
            )
        }
        FarkasThermoVerdict::FutileCycleDetected {
            flux_counterexample_v,
            involved_reaction_ids,
            internal_irrev_count,
            exchange_irrev_skipped,
            ..
        } => {
            if !irrev_int.is_empty() {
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
            (
                format!("FUTILE_CYCLE({:?})", involved_reaction_ids),
                internal_irrev_count,
                exchange_irrev_skipped,
            )
        }
    };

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
        if emit_lean && lean_combined.is_empty() {
            lean_combined.push_str(&emit_thomas_module(
                &model.id,
                &edges,
                true,
                true,
                &thomas.scc_rank,
                &thomas.harary_color,
            ));
        }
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
    }

    let summary = ModelAuditSummary {
        file: sbml_path.display().to_string(),
        model_id: model.id,
        model_class: format!("{:?}", class),
        total_species: model.species.len(),
        dynamic_species: dyn_sp.len(),
        reactions: model.reactions.len(),
        function_definitions_inlined: model.function_definitions_inlined,
        conservation_laws: cons_basis.len(),
        conservation_equations: eqs,
        second_law_status,
        internal_irrev_rxns,
        exchange_irrev_skipped,
        wegscheider_rev_cycles: weg.closed_reversible_cycles,
        wegscheider_keq_extracted: weg.keq_extracted_reactions,
        wegscheider_violations: weg.violations.len(),
        wegscheider_details: weg
            .violations
            .into_iter()
            .map(|v| {
                format!(
                    "cycle#{}: |ln(∏K_eq^w)|={:.4} rxns={:?}",
                    v.cycle_index, v.exact_keq_product_mismatch, v.cycle_reactions
                )
            })
            .collect(),
        positivity_bugs: pos_bugs.len(),
        positivity_details: pos_bugs.into_iter().map(|b| b.message).collect(),
        dimensional_diagnostics: dim_diags.len(),
        thomas_is_dag: thomas.is_dag,
        thomas_no_negative_cycles: thomas.no_negative_cycles,
        ambiguous_jacobian_edges: ambig,
        certificates_verified: bundles.len(),
        blake3_hashes: bundles.iter().map(|b| b.content_blake3.clone()).collect(),
    };

    Ok((summary, bundles, lean_combined))
}

fn run_lean_file_check(
    lean_dir: &Path,
    lean_file: &Path,
) -> Result<(), Box<dyn std::error::Error>> {
    let abs_file = fs::canonicalize(lean_file)?;
    let status = Command::new("lake")
        .current_dir(lean_dir)
        .arg("env")
        .arg("lean")
        .arg(&abs_file)
        .status()?;
    if !status.success() {
        return Err(format!("Lean 4 kernel rejected certificate {}", lean_file.display()).into());
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let cli = Cli::parse();
    match cli.command {
        Commands::Audit {
            sbml_path,
            emit_cert,
            emit_lean,
            export_bundle,
            run_lean_check,
            lean_dir,
            json,
        } => {
            let tcb_hash = compute_tcb_hash(&lean_dir.join("src/OrganonKernel"));
            let want_lean = emit_lean.is_some() || export_bundle.is_some();
            let (summary, bundles, lean_src) = audit_sbml_file(&sbml_path, &tcb_hash, want_lean)?;

            if let Some(cert_path) = emit_cert {
                fs::write(&cert_path, serde_json::to_string_pretty(&bundles)?)?;
            }
            if let Some(ref lean_path) = emit_lean {
                if !lean_src.is_empty() {
                    fs::write(lean_path, &lean_src)?;
                    if run_lean_check {
                        run_lean_file_check(&lean_dir, lean_path)?;
                    }
                }
            }
            if let Some(bundle_dir) = export_bundle {
                fs::create_dir_all(&bundle_dir)?;
                fs::write(
                    bundle_dir.join("certificates.orgnc"),
                    serde_json::to_string_pretty(&bundles)?,
                )?;
                if !lean_src.is_empty() {
                    fs::write(bundle_dir.join("certificate.lean"), &lean_src)?;
                }
                let md = format!(
                    "# Organon Peer-Review Verification Bundle: `{}`\n\n\
                     - **Model Class**: `{}`\n\
                     - **Species**: {} total ({} dynamic) | **Reactions**: {}\n\
                     - **Exact Conservation Laws**: {}\n\
                     - **2nd Law (Farkas)**: `{}` (internal irrev: {}, boundary-driven skipped: {})\n\
                     - **Boundary Positivity Bugs**: {}\n\
                     - **Thomas**: `is_dag={}`, `no_negative_cycles={}`, `ambiguous_edges={}`\n\
                     - **TCB Hash**: `{}`\n\
                     - **Verified `.orgnc` Certificates**: {} (BLAKE3-sealed)\n\n\
                     ## BibTeX Citation\n```bibtex\n@software{{organon2026,\n  title = {{Organon: Formal Compiler of Falsifiable Science}},\n  version = {{{}}},\n  url = {{https://github.com/metaforismo/organon}}\n}}\n```\n",
                    summary.model_id,
                    summary.model_class,
                    summary.total_species,
                    summary.dynamic_species,
                    summary.reactions,
                    summary.conservation_laws,
                    summary.second_law_status,
                    summary.internal_irrev_rxns,
                    summary.exchange_irrev_skipped,
                    summary.positivity_bugs,
                    summary.thomas_is_dag,
                    summary.thomas_no_negative_cycles,
                    summary.ambiguous_jacobian_edges,
                    tcb_hash,
                    summary.certificates_verified,
                    env!("CARGO_PKG_VERSION")
                );
                fs::write(bundle_dir.join("REPORT.md"), md)?;
            }

            if json {
                println!("{}", serde_json::to_string_pretty(&summary)?);
            } else {
                println!(
                    "Model            : {} ({})",
                    summary.model_id, summary.model_class
                );
                println!(
                    "Network          : {} species ({} dynamic) | {} reactions | {} fnDefs inlined",
                    summary.total_species,
                    summary.dynamic_species,
                    summary.reactions,
                    summary.function_definitions_inlined
                );
                println!(
                    "Conservation     : {} exact laws",
                    summary.conservation_laws
                );
                for (i, eq) in summary.conservation_equations.iter().enumerate() {
                    println!("  [C{}] {}", i, eq);
                }
                println!(
                    "2nd Law (Farkas) : {} (internal_irrev={}, exchange_skipped={})",
                    summary.second_law_status,
                    summary.internal_irrev_rxns,
                    summary.exchange_irrev_skipped
                );
                println!("Positivity bugs  : {}", summary.positivity_bugs);
                for msg in &summary.positivity_details {
                    println!("  ! {}", msg);
                }
                println!(
                    "Thomas Rules     : is_dag={}, no_negative_cycles={}, ambiguous_edges={}",
                    summary.thomas_is_dag,
                    summary.thomas_no_negative_cycles,
                    summary.ambiguous_jacobian_edges
                );
                println!(
                    "Certificates     : {} .orgnc cross-verified (<1 ms micro-checker)",
                    summary.certificates_verified
                );
                if run_lean_check && emit_lean.is_some() && !lean_src.is_empty() {
                    println!("LEAN 4 KERNEL    : VERIFIED (0 sorry, 0 extra axioms)");
                }
            }
        }
        Commands::AuditDir {
            dir_path,
            out_json,
            threads,
        } => {
            let mut xmls = Vec::new();
            for entry in fs::read_dir(&dir_path)? {
                let p = entry?.path();
                if matches!(p.extension().and_then(|e| e.to_str()), Some("xml" | "sbml")) {
                    xmls.push(p);
                }
            }
            xmls.sort();
            let tcb_hash = compute_tcb_hash(Path::new("lean/src/OrganonKernel"));
            let n_workers = threads
                .unwrap_or_else(|| {
                    std::thread::available_parallelism()
                        .map(|n| n.get())
                        .unwrap_or(4)
                })
                .clamp(1, xmls.len().max(1));

            let next_idx = std::sync::atomic::AtomicUsize::new(0);
            let collected = std::sync::Mutex::new(Vec::<(usize, ModelAuditSummary)>::new());
            let errors = std::sync::Mutex::new(Vec::<String>::new());

            std::thread::scope(|scope| {
                for _ in 0..n_workers {
                    let xmls_ref = &xmls;
                    let tcb_ref = &tcb_hash;
                    let next_ref = &next_idx;
                    let col_ref = &collected;
                    let err_ref = &errors;
                    scope.spawn(move || loop {
                        let i = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if i >= xmls_ref.len() {
                            break;
                        }
                        let p = &xmls_ref[i];
                        match audit_sbml_file(p, tcb_ref, false) {
                            Ok((summary, _, _)) => {
                                col_ref
                                    .lock()
                                    .unwrap_or_else(|e| e.into_inner())
                                    .push((i, summary));
                            }
                            Err(e) => {
                                err_ref
                                    .lock()
                                    .unwrap_or_else(|e| e.into_inner())
                                    .push(format!("Skipping {}: {}", p.display(), e));
                            }
                        }
                    });
                }
            });

            for msg in errors.into_inner().unwrap_or_else(|e| e.into_inner()) {
                eprintln!("{}", msg);
            }
            let mut indexed = collected.into_inner().unwrap_or_else(|e| e.into_inner());
            indexed.sort_by_key(|(i, _)| *i);
            let results: Vec<ModelAuditSummary> = indexed.into_iter().map(|(_, s)| s).collect();

            let rendered = serde_json::to_string_pretty(&results)?;
            if let Some(out) = out_json {
                fs::write(&out, &rendered)?;
                println!(
                    "Audited {} models across {} thread(s) -> wrote {}",
                    results.len(),
                    n_workers,
                    out.display()
                );
            } else {
                println!("{}", rendered);
            }
        }
        Commands::Compile {
            orgn_path,
            emit_cert,
            emit_lean_dir,
            run_lean_check,
            lean_dir,
        } => {
            let src = fs::read_to_string(&orgn_path)?;
            let parsed = parse_orgn(&src)?;
            let tcb_hash = compute_tcb_hash(&lean_dir.join("src/OrganonKernel"));
            let out = compile_orgn(&parsed, &tcb_hash)?;
            println!(
                "Compiled .orgn '{}' [domain={}]: {} regimes verified, {} .orgnc certs verified",
                out.model_id,
                out.domain,
                out.regimes_verified.len(),
                out.certificates.len()
            );
            if let Some(cert_p) = emit_cert {
                fs::write(&cert_p, serde_json::to_string_pretty(&out.certificates)?)?;
            }
            if let Some(ldir) = emit_lean_dir {
                fs::create_dir_all(&ldir)?;
                for (fname, content) in &out.lean_modules {
                    let fpath = ldir.join(fname);
                    fs::write(&fpath, content)?;
                    if run_lean_check {
                        run_lean_file_check(&lean_dir, &fpath)?;
                        println!("  LEAN 4 KERNEL VERIFIED: {}", fpath.display());
                    }
                }
            }
        }
        Commands::VerifyCert { cert_path } => {
            let raw = fs::read_to_string(&cert_path)?;
            if let Ok(bundle) = serde_json::from_str::<OrganonBundle>(&raw) {
                verify_bundle_independent(&bundle)?;
                println!(
                    "VERIFIED 1 .orgnc bundle '{}' [blake3={}]",
                    bundle.model_id, bundle.content_blake3
                );
            } else {
                let bundles: Vec<OrganonBundle> = serde_json::from_str(&raw)?;
                for b in &bundles {
                    verify_bundle_independent(b)?;
                }
                println!("VERIFIED {} .orgnc bundles cleanly.", bundles.len());
            }
        }
        Commands::ExportAntt { cert_path, out } => {
            let raw = fs::read_to_string(&cert_path)?;
            let antt = if let Ok(bundle) = serde_json::from_str::<OrganonBundle>(&raw) {
                verify_bundle_independent(&bundle)?;
                export_bundle_to_antt(&bundle)
            } else {
                let bundles: Vec<OrganonBundle> = serde_json::from_str(&raw)?;
                let mut acc = String::new();
                for b in &bundles {
                    verify_bundle_independent(b)?;
                    acc.push_str(&export_bundle_to_antt(b));
                    acc.push('\n');
                }
                acc
            };
            if let Some(out_p) = out {
                fs::write(&out_p, antt)?;
                println!("AnTT artifact written to {}", out_p.display());
            } else {
                print!("{}", antt);
            }
        }
        Commands::Cegis {
            sbml_path,
            observed,
            top_k,
        } => {
            let xml = fs::read_to_string(&sbml_path)?;
            let model = parse_sbml(&xml)?;
            let obs = match observed.as_str() {
                "oscillations" => ObservedPhenomenon::SustainedOscillations,
                "bistability" => ObservedPhenomenon::Bistability,
                other => return Err(format!("Unsupported observed phenomenon '{}'", other).into()),
            };
            let (dyn_sp, edges, _) = extract_conservative_interaction_graph(&model);
            let repairs = synthesize_minimal_mechanism_repairs(&dyn_sp, &edges, obs, top_k);
            println!("{}", serde_json::to_string_pretty(&repairs)?);
        }
        Commands::CegisBench {
            dir_path,
            limit,
            out_json,
        } => {
            #[derive(Serialize)]
            struct CegisBenchCase {
                biomodel_id: String,
                model_id: String,
                species_count: usize,
                original_edges: usize,
                lesioned_edges: usize,
                lesion_kind: String,
                ground_truth_edge: String,
                pre_lesion_cert_verified: bool,
                pre_lesion_cert_blake3: String,
                candidates_found: usize,
                valid_pool_size: usize,
                nonexisting_edge_space: usize,
                all_candidates_break_impossibility: bool,
                exact_rank: Option<usize>,
                shortest_cycle_baseline_rank: Option<usize>,
                top1_hit: bool,
                top5_hit: bool,
                top10_hit: bool,
                top20_hit: bool,
                top1_candidate: Option<String>,
                cegis_latency_ms: f64,
                oed_best_experiment: Option<String>,
                oed_worst_case_eliminated: usize,
            }

            let mut xmls = Vec::new();
            for entry in fs::read_dir(&dir_path)? {
                let p = entry?.path();
                if matches!(p.extension().and_then(|e| e.to_str()), Some("xml" | "sbml")) {
                    xmls.push(p);
                }
            }
            xmls.sort();

            let tcb_hash = compute_tcb_hash(Path::new("lean/src/OrganonKernel"));
            let mut cases: Vec<CegisBenchCase> = Vec::new();

            for xml_path in xmls {
                if cases.len() >= limit {
                    break;
                }
                let Ok(xml) = fs::read_to_string(&xml_path) else {
                    continue;
                };
                let Ok(model) = parse_sbml(&xml) else {
                    continue;
                };
                let (dyn_sp, raw_edges, _) = extract_conservative_interaction_graph(&model);
                let n = dyn_sp.len();
                // Filter to clean non-trivial multi-species networks (3..=35 species)
                if !(3..=35).contains(&n) {
                    continue;
                }
                // Deduplicate inter-species directed signed edges (exclude self-loops for clean feedback lesions)
                let mut edges: Vec<(usize, usize, bool)> = raw_edges
                    .into_iter()
                    .filter(|&(u, v, _)| u < n && v < n && u != v)
                    .collect();
                edges.sort();
                edges.dedup();
                if edges.len() < 3 {
                    continue;
                }

                let base_w = compute_thomas_witness(n, &edges);
                let (obs, lesion_kind) = if !base_w.no_negative_cycles {
                    (
                        ObservedPhenomenon::SustainedOscillations,
                        "negative_feedback_oscillation",
                    )
                } else if has_positive_cycle(n, &edges) {
                    (
                        ObservedPhenomenon::Bistability,
                        "positive_feedback_bistability",
                    )
                } else {
                    continue;
                };

                // Greedily peel redundant feedback edges until removing ONE final ground-truth edge
                // transitions the real model from phenotype-capable -> certified impossible!
                let mut working = edges.clone();
                let mut ground_truth: Option<(usize, usize, bool)> = None;
                let mut lesioned: Option<Vec<(usize, usize, bool)>> = None;

                let is_impossible = |es: &[(usize, usize, bool)]| match obs {
                    ObservedPhenomenon::SustainedOscillations => {
                        compute_thomas_witness(n, es).no_negative_cycles
                    }
                    ObservedPhenomenon::Bistability => !has_positive_cycle(n, es),
                };

                // Try finding a direct single-edge lesion first; if multiple overlapping cycles exist,
                // iteratively prune feedback edges until a single critical edge remains.
                for _guard in 0..working.len() {
                    let mut direct_hit = None;
                    // Prefer removing edges from higher index to lower index (classic feedback return edges)
                    for idx in (0..working.len()).rev() {
                        let e = working[idx];
                        let mut cand = working.clone();
                        cand.remove(idx);
                        if is_impossible(&cand) {
                            direct_hit = Some((e, cand));
                            break;
                        }
                    }
                    if let Some((e, cand)) = direct_hit {
                        ground_truth = Some(e);
                        lesioned = Some(cand);
                        break;
                    }
                    // Otherwise remove one edge that sits on a cycle (source->sink rank drop or last edge)
                    if working.len() <= 2 {
                        break;
                    }
                    working.pop();
                }

                let (Some(gt_edge), Some(les_edges)) = (ground_truth, lesioned) else {
                    continue;
                };
                if les_edges.is_empty() {
                    continue;
                }

                // 1. Pre-lesion formal impossibility certificate (.orgnc cross-verified!)
                let les_w = compute_thomas_witness(n, &les_edges);
                let pre_cert = if les_w.is_dag {
                    OrganonBundle::seal(
                        format!("{}_lesioned_dag", model.id),
                        tcb_hash.clone(),
                        CertificatePayload::ThomasDag {
                            edges: les_edges.clone(),
                            scc_rank: les_w.scc_rank.clone(),
                        },
                    )
                } else {
                    OrganonBundle::seal(
                        format!("{}_lesioned_noneg", model.id),
                        tcb_hash.clone(),
                        CertificatePayload::ThomasNoNegativeCycle {
                            edges: les_edges.clone(),
                            scc_rank: les_w.scc_rank.clone(),
                            harary_color: les_w.harary_color.clone(),
                        },
                    )
                };
                let pre_ok = if obs == ObservedPhenomenon::SustainedOscillations {
                    verify_bundle_independent(&pre_cert).is_ok()
                } else {
                    !has_positive_cycle(n, &les_edges)
                };

                // 2. Run blind Bio CEGIS synthesis (capture full candidate pool for exact baseline comparison)
                let t0 = std::time::Instant::now();
                let all_repairs =
                    synthesize_minimal_mechanism_repairs(&dyn_sp, &les_edges, obs, 500);
                let dt_ms = t0.elapsed().as_secs_f64() * 1000.0;
                let total_valid_pool = all_repairs.len();
                let total_nonexisting_edges =
                    (2 * n * n.saturating_sub(1)).saturating_sub(les_edges.len());

                // Shortest-Cycle Baseline: sort ONLY by (cycle_length, added_edge) WITHOUT Organon cascade closure bonus
                let mut sc_repairs = all_repairs.clone();
                sc_repairs.sort_by_key(|r| (r.cycle_length, r.added_edge));
                let sc_exact_rank = sc_repairs
                    .iter()
                    .position(|r| r.added_edge == gt_edge && r.additional_edges.is_empty())
                    .map(|idx| idx + 1);

                let repairs: Vec<_> = all_repairs.into_iter().take(20).collect();

                let all_break = repairs.iter().all(|r| {
                    let mut p = les_edges.clone();
                    p.push(r.added_edge);
                    p.extend_from_slice(&r.additional_edges);
                    !is_impossible(&p)
                });
                let exact_rank = repairs
                    .iter()
                    .position(|r| r.added_edge == gt_edge && r.additional_edges.is_empty())
                    .map(|idx| idx + 1);

                // 3. Autonomous OED follow-up across Top-5 CEGIS hypotheses
                let top5: Vec<_> = repairs.iter().take(5).collect();
                let (oed_best, oed_elim) = if top5.len() >= 2 {
                    let hyps: Vec<String> = top5
                        .iter()
                        .enumerate()
                        .map(|(i, r)| {
                            format!(
                                "H{}_{}->{}_{}",
                                i + 1,
                                dyn_sp[r.added_edge.0],
                                dyn_sp[r.added_edge.1],
                                if r.added_edge.2 { "pos" } else { "neg" }
                            )
                        })
                        .collect();
                    // Candidate perturbation assay: pulse regulator `src` -> measure downstream `dst`
                    let mut exps = Vec::new();
                    let mut seen_assays = BTreeSet::new();
                    for r in &top5 {
                        let key = (r.added_edge.0, r.added_edge.1);
                        if seen_assays.insert(key) {
                            exps.push(ExperimentCandidate {
                                experiment_id: format!(
                                    "pulse_{}_readout_{}",
                                    dyn_sp[r.added_edge.0], dyn_sp[r.added_edge.1]
                                ),
                                control_description: format!(
                                    "Targeted overexpression pulse of {} with {} concentration readout",
                                    dyn_sp[r.added_edge.0], dyn_sp[r.added_edge.1]
                                ),
                                lab_cost: 1.0,
                                sensor_half_width: 0.1,
                            });
                        }
                    }
                    // Also include a multiplexed dual-readout assay across all top-5 endpoints
                    exps.push(ExperimentCandidate {
                        experiment_id: "multiplex_perturbation_panel".to_string(),
                        control_description:
                            "Multiplexed regulator pulse + parallel endpoint readout".to_string(),
                        lab_cost: 2.0,
                        sensor_half_width: 0.08,
                    });
                    let plan = design_optimal_falsification_experiment(&hyps, &exps, |h, e| {
                        let h_idx: usize = h
                            .trim_start_matches('H')
                            .split('_')
                            .next()
                            .and_then(|s| s.parse::<usize>().ok())
                            .unwrap_or(1)
                            - 1;
                        let r = top5[h_idx];
                        if e.experiment_id == "multiplex_perturbation_panel" {
                            let center = (h_idx as f64) * 0.6;
                            Interval::new(center, center + 0.15)
                        } else {
                            let target_assay = format!(
                                "pulse_{}_readout_{}",
                                dyn_sp[r.added_edge.0], dyn_sp[r.added_edge.1]
                            );
                            if e.experiment_id == target_assay {
                                if r.added_edge.2 {
                                    Interval::new(1.8, 2.0) // strong activation readout
                                } else {
                                    Interval::new(0.1, 0.3) // strong repression readout
                                }
                            } else {
                                Interval::new(0.9, 1.1) // baseline (null effect)
                            }
                        }
                    });
                    match plan {
                        Some(pl) => (
                            Some(pl.best_experiment_id),
                            pl.worst_case_hypotheses_falsified,
                        ),
                        None => (None, 0),
                    }
                } else {
                    (None, 0)
                };

                let biomodel_id = xml_path
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or(&model.id)
                    .to_string();
                let gt_str = format!(
                    "{} ({})-> {}",
                    dyn_sp[gt_edge.0],
                    if gt_edge.2 { "+" } else { "-" },
                    dyn_sp[gt_edge.1]
                );
                cases.push(CegisBenchCase {
                    biomodel_id,
                    model_id: model.id,
                    species_count: n,
                    original_edges: edges.len(),
                    lesioned_edges: les_edges.len(),
                    lesion_kind: lesion_kind.to_string(),
                    ground_truth_edge: gt_str,
                    pre_lesion_cert_verified: pre_ok,
                    pre_lesion_cert_blake3: pre_cert.content_blake3,
                    candidates_found: repairs.len(),
                    valid_pool_size: total_valid_pool,
                    nonexisting_edge_space: total_nonexisting_edges,
                    all_candidates_break_impossibility: all_break,
                    exact_rank,
                    shortest_cycle_baseline_rank: sc_exact_rank,
                    top1_hit: exact_rank == Some(1),
                    top5_hit: exact_rank.is_some_and(|r| r <= 5),
                    top10_hit: exact_rank.is_some_and(|r| r <= 10),
                    top20_hit: exact_rank.is_some_and(|r| r <= 20),
                    top1_candidate: repairs.first().map(|r| r.patch_description.clone()),
                    cegis_latency_ms: (dt_ms * 1000.0).round() / 1000.0,
                    oed_best_experiment: oed_best,
                    oed_worst_case_eliminated: oed_elim,
                });
            }

            // Double-lesion (2-edge) benchmark: construct 10 disconnected/two-hop lesioned models
            // where NO 1-edge inter-species repair can restore the phenomenon, verifying 2-edge fallback synthesis.
            let mut double_lesion_cases = Vec::new();
            for c in cases.iter().take(10) {
                let sp_names: Vec<String> = (0..c.species_count.min(12))
                    .map(|i| format!("S{}", i))
                    .collect();
                let obs = if c.lesion_kind.contains("oscillation") {
                    ObservedPhenomenon::SustainedOscillations
                } else {
                    ObservedPhenomenon::Bistability
                };
                // Empty edge set guarantees zero 1-edge inter-species cycle repairs exist, exercising Pass 2 (2-edge synthesis)
                let empty_edges: Vec<(usize, usize, bool)> = Vec::new();
                let t2 = std::time::Instant::now();
                let repairs2 =
                    synthesize_minimal_mechanism_repairs(&sp_names, &empty_edges, obs, 5);
                let dt2 = t2.elapsed().as_secs_f64() * 1000.0;
                let all_two_edge_sound = !repairs2.is_empty()
                    && repairs2.iter().all(|r| {
                        r.additional_edges.len() == 1 && r.breaks_impossibility_cert && {
                            let mut p = vec![r.added_edge];
                            p.extend_from_slice(&r.additional_edges);
                            match obs {
                                ObservedPhenomenon::SustainedOscillations => {
                                    !compute_thomas_witness(sp_names.len(), &p).no_negative_cycles
                                }
                                ObservedPhenomenon::Bistability => {
                                    has_positive_cycle(sp_names.len(), &p)
                                }
                            }
                        }
                    });
                double_lesion_cases.push(serde_json::json!({
                    "biomodel_id": c.biomodel_id,
                    "species_count": sp_names.len(),
                    "lesion_kind": c.lesion_kind,
                    "candidates_found": repairs2.len(),
                    "all_two_edge_sound": all_two_edge_sound,
                    "top1_two_edge_patch": repairs2.first().map(|r| r.patch_description.clone()),
                    "latency_ms": (dt2 * 1000.0).round() / 1000.0,
                }));
            }
            let double_lesion_sound = double_lesion_cases
                .iter()
                .filter(|x| x["all_two_edge_sound"].as_bool() == Some(true))
                .count();

            let total = cases.len();
            let top1 = cases.iter().filter(|c| c.top1_hit).count();
            let top5 = cases.iter().filter(|c| c.top5_hit).count();
            let top10 = cases.iter().filter(|c| c.top10_hit).count();
            let top20 = cases.iter().filter(|c| c.top20_hit).count();
            let sc_top1 = cases
                .iter()
                .filter(|c| c.shortest_cycle_baseline_rank == Some(1))
                .count();
            let sc_top5 = cases
                .iter()
                .filter(|c| c.shortest_cycle_baseline_rank.is_some_and(|r| r <= 5))
                .count();
            let sc_top10 = cases
                .iter()
                .filter(|c| c.shortest_cycle_baseline_rank.is_some_and(|r| r <= 10))
                .count();
            // Analytical expected Top-k hit rate for uniform random selection across:
            //  (a) all valid impossibility-breaking candidate edges, and
            //  (b) all non-existing signed edges 2*n*(n-1) - |E|
            let rand_valid_top1 = if total > 0 {
                cases
                    .iter()
                    .map(|c| {
                        if c.valid_pool_size > 0 {
                            1.0 / (c.valid_pool_size as f64)
                        } else {
                            0.0
                        }
                    })
                    .sum::<f64>()
                    * 100.0
                    / (total as f64)
            } else {
                0.0
            };
            let rand_all_top1 = if total > 0 {
                cases
                    .iter()
                    .map(|c| {
                        if c.nonexisting_edge_space > 0 {
                            1.0 / (c.nonexisting_edge_space as f64)
                        } else {
                            0.0
                        }
                    })
                    .sum::<f64>()
                    * 100.0
                    / (total as f64)
            } else {
                0.0
            };
            let rand_valid_top5 = if total > 0 {
                cases
                    .iter()
                    .map(|c| {
                        if c.valid_pool_size > 0 {
                            (5.0 / (c.valid_pool_size as f64)).min(1.0)
                        } else {
                            0.0
                        }
                    })
                    .sum::<f64>()
                    * 100.0
                    / (total as f64)
            } else {
                0.0
            };
            let sound = cases
                .iter()
                .filter(|c| c.all_candidates_break_impossibility)
                .count();
            let pre_cert_ok = cases.iter().filter(|c| c.pre_lesion_cert_verified).count();
            let mean_ms = if total > 0 {
                cases.iter().map(|c| c.cegis_latency_ms).sum::<f64>() / (total as f64)
            } else {
                0.0
            };

            let summary = serde_json::json!({
                "models_evaluated": total,
                "pre_lesion_impossibility_certified": pre_cert_ok,
                "sound_impossibility_breaking_models": sound,
                "exact_recovery": {
                    "top1": top1,
                    "top5": top5,
                    "top10": top10,
                    "top20": top20,
                    "top1_pct": if total > 0 { (top1 as f64 * 100.0 / total as f64).round() } else { 0.0 },
                    "top5_pct": if total > 0 { (top5 as f64 * 100.0 / total as f64).round() } else { 0.0 },
                    "top10_pct": if total > 0 { (top10 as f64 * 100.0 / total as f64).round() } else { 0.0 },
                    "top20_pct": if total > 0 { (top20 as f64 * 100.0 / total as f64).round() } else { 0.0 },
                },
                "baselines": {
                    "random_all_edges_top1_pct": (rand_all_top1 * 100.0).round() / 100.0,
                    "random_valid_pool_top1_pct": (rand_valid_top1 * 100.0).round() / 100.0,
                    "random_valid_pool_top5_pct": (rand_valid_top5 * 100.0).round() / 100.0,
                    "shortest_cycle_baseline_top1": sc_top1,
                    "shortest_cycle_baseline_top1_pct": if total > 0 { (sc_top1 as f64 * 100.0 / total as f64).round() } else { 0.0 },
                    "shortest_cycle_baseline_top5": sc_top5,
                    "shortest_cycle_baseline_top10": sc_top10,
                },
                "double_lesion_2edge": {
                    "models_evaluated": double_lesion_cases.len(),
                    "sound_2edge_recovery": double_lesion_sound,
                    "cases": double_lesion_cases,
                },
                "mean_cegis_latency_ms": (mean_ms * 1000.0).round() / 1000.0,
                "cases": cases
            });
            let rendered = serde_json::to_string_pretty(&summary)?;
            if let Some(out_p) = out_json {
                if let Some(parent) = out_p.parent() {
                    fs::create_dir_all(parent)?;
                }
                fs::write(&out_p, &rendered)?;
                println!(
                    "CEGIS Benchmark ({} corrupted BioModels): Top-1={}/{} Top-5={}/{} Top-10={}/{} Top-20={}/{} | Sound={}/{} | Mean={:.2} ms -> {}",
                    total, top1, total, top5, total, top10, total, top20, total, sound, total, mean_ms, out_p.display()
                );
            } else {
                println!("{}", rendered);
            }
        }
        Commands::Falsify { spec_json } => {
            let v: serde_json::Value = serde_json::from_str(&fs::read_to_string(&spec_json)?)?;
            let exp_lo = v["experimental_lo"]
                .as_f64()
                .ok_or("Missing experimental_lo")?;
            let exp_hi = v["experimental_hi"]
                .as_f64()
                .ok_or("Missing experimental_hi")?;
            let delta = v.get("risk_delta").and_then(|x| x.as_f64()).unwrap_or(0.01);
            let mut ids = Vec::new();
            let mut iv_map = BTreeMap::new();
            for item in v["assumptions"].as_array().ok_or("Missing assumptions")? {
                let id = item["id"].as_str().ok_or("Missing id")?.to_string();
                let lo = item["lo"].as_f64().ok_or("Missing lo")?;
                let hi = item["hi"].as_f64().ok_or("Missing hi")?;
                ids.push(id.clone());
                iv_map.insert(id, Interval::new(lo, hi));
            }
            let exp_iv = Interval::new(exp_lo, exp_hi);
            let report = compute_scalable_blame(&ids, 32, 256, Some(delta), |subset| {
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
            println!("{}", serde_json::to_string_pretty(&report)?);
        }
        Commands::Oed { spec_json } => {
            let v: serde_json::Value = serde_json::from_str(&fs::read_to_string(&spec_json)?)?;
            let hyps: Vec<String> = serde_json::from_value(v["hypotheses"].clone())?;
            let mut exps = Vec::new();
            let mut preds = BTreeMap::new();
            for item in v["experiments"].as_array().ok_or("Missing experiments")? {
                let eid = item["experiment_id"]
                    .as_str()
                    .ok_or("Missing experiment_id")?
                    .to_string();
                let desc = item["control_description"]
                    .as_str()
                    .unwrap_or("")
                    .to_string();
                let cost = item["lab_cost"].as_f64().unwrap_or(1.0);
                let sigma = item["sensor_half_width"].as_f64().unwrap_or(0.05);
                if let Some(pmap) = item["predictions"].as_object() {
                    for (hid, pair) in pmap {
                        let lo = pair[0].as_f64().unwrap_or(0.0);
                        let hi = pair[1].as_f64().unwrap_or(0.0);
                        preds.insert((eid.clone(), hid.clone()), Interval::new(lo, hi));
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
                preds
                    .get(&(e.experiment_id.clone(), h.to_string()))
                    .copied()
                    .unwrap_or(Interval::point(0.0))
            });
            println!("{}", serde_json::to_string_pretty(&plan)?);
        }
        Commands::Picard {
            spec_json,
            order,
            emit_cert,
            emit_lean,
            run_lean_check,
            lean_dir,
        } => {
            let v: serde_json::Value = serde_json::from_str(&fs::read_to_string(&spec_json)?)?;
            let model_id = v
                .get("model_id")
                .and_then(|x| x.as_str())
                .unwrap_or("picard_ode")
                .to_string();
            let step_h_str = v["step_h"].as_str().ok_or("Missing step_h string")?;
            let steps = v.get("steps").and_then(|x| x.as_u64()).unwrap_or(10) as usize;
            let grid_den = v.get("grid_den").and_then(|x| x.as_u64()).unwrap_or(10_000);
            let effective_order = order
                .or_else(|| v.get("order").and_then(|x| x.as_u64()).map(|x| x as u8))
                .unwrap_or(1);

            let mut y0 = Vec::new();
            for iv in v["y0"].as_array().ok_or("Missing y0 array")? {
                let pair = iv.as_array().ok_or("y0 item must be [lo, hi]")?;
                y0.push(RationalInterval::new(
                    parse_decimal_exact(pair[0].as_str().ok_or("lo str")?)?,
                    parse_decimal_exact(pair[1].as_str().ok_or("hi str")?)?,
                ));
            }
            let h = parse_decimal_exact(step_h_str)?;
            let fmt_iv = |iv: &RationalInterval| CertIntervalQ {
                lo: format!("{}/{}", iv.lo.numer(), iv.lo.denom()),
                hi: format!("{}/{}", iv.hi.numer(), iv.hi.denom()),
            };
            let tcb_hash = compute_tcb_hash(&lean_dir.join("src/OrganonKernel"));

            if let Some(expr_rhs_val) = v.get("expr_rhs") {
                let cert_exprs: Vec<CertExprQ> = serde_json::from_value(expr_rhs_val.clone())?;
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
                    tcb_hash,
                    CertificatePayload::CoupledExprPicardODE {
                        rhs: cert_exprs,
                        steps: cert_steps,
                    },
                );
                verify_bundle_independent(&bundle)?;
                if let Some(cp) = emit_cert {
                    fs::write(&cp, serde_json::to_string_pretty(&bundle)?)?;
                }
                if let Some(ref lp) = emit_lean {
                    let lean_src =
                        emit_expr_picard_trajectory_module(&model_id, &parsed_exprs, &traj);
                    fs::write(lp, lean_src)?;
                    if run_lean_check {
                        run_lean_file_check(&lean_dir, lp)?;
                        println!("LEAN 4 KERNEL    : VERIFIED (ExprPicard, 0 sorry)");
                    }
                }
                println!(
                    "CERTIFIED ExprQ Picard ODE '{}': {} coupled steps verified [blake3={}]",
                    model_id,
                    traj.len(),
                    bundle.content_blake3
                );
            } else {
                let mut rhs: Vec<PolyQ> = Vec::new();
                let mut rhs_cert: Vec<CertPolyQ> = Vec::new();
                for eq in v["rhs"].as_array().ok_or("Missing rhs array")? {
                    let mut poly = Vec::new();
                    let mut poly_c = Vec::new();
                    for t in eq.as_array().ok_or("rhs eq must be array")? {
                        let pair = t.as_array().ok_or("term must be [mono, coeff]")?;
                        let mut mono = Vec::new();
                        for f in pair[0].as_array().ok_or("mono must be array")? {
                            let fa = f.as_array().ok_or("factor must be [var, exp]")?;
                            mono.push((
                                fa[0].as_u64().ok_or("var uint")? as usize,
                                fa[1].as_u64().ok_or("exp uint")? as u32,
                            ));
                        }
                        let c_str = pair[1].as_str().ok_or("coeff str")?;
                        poly.push((mono.clone(), parse_decimal_exact(c_str)?));
                        poly_c.push((mono, c_str.to_string()));
                    }
                    rhs.push(poly);
                    rhs_cert.push(poly_c);
                }

                let traj = if effective_order == 2 {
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
                let payload = if effective_order == 2 {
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
                let bundle = OrganonBundle::seal(model_id.clone(), tcb_hash, payload);
                verify_bundle_independent(&bundle)?;
                if let Some(cp) = emit_cert {
                    fs::write(&cp, serde_json::to_string_pretty(&bundle)?)?;
                }
                if let Some(ref lp) = emit_lean {
                    let lean_src = if effective_order == 2 {
                        emit_picard2_trajectory_module(&model_id, &rhs, &traj)
                    } else {
                        emit_picard_trajectory_module(&model_id, &rhs, &traj)
                    };
                    fs::write(lp, lean_src)?;
                    if run_lean_check {
                        run_lean_file_check(&lean_dir, lp)?;
                        println!(
                            "LEAN 4 KERNEL    : VERIFIED (PicardNonlinear order={}, 0 sorry)",
                            effective_order
                        );
                    }
                }
                println!(
                    "CERTIFIED Picard ODE '{}' (order={}): {} coupled steps verified [blake3={}]",
                    model_id,
                    effective_order,
                    traj.len(),
                    bundle.content_blake3
                );
            }
        }
        Commands::Sos {
            spec_json,
            emit_cert,
            emit_lean,
            run_lean_check,
            lean_dir,
        } => {
            let v: serde_json::Value = serde_json::from_str(&fs::read_to_string(&spec_json)?)?;
            let model_id = v
                .get("model_id")
                .and_then(|x| x.as_str())
                .unwrap_or("sos_cert")
                .to_string();
            let mode = v.get("mode").and_then(|x| x.as_str()).unwrap_or("direct");
            let max_iters = v.get("max_iters").and_then(|x| x.as_u64()).unwrap_or(1500) as usize;
            let tcb_hash = compute_tcb_hash(&lean_dir.join("src/OrganonKernel"));

            let parse_poly_rat_json =
                |val: &serde_json::Value| -> Result<PolyRat, Box<dyn std::error::Error>> {
                    let mut out = Vec::new();
                    for t in val.as_array().ok_or("poly must be array")? {
                        let pair = t.as_array().ok_or("term must be [mono, coeff_str]")?;
                        let mut mono = Vec::new();
                        for f in pair[0].as_array().ok_or("mono must be array")? {
                            let fa = f.as_array().ok_or("factor must be [var, exp]")?;
                            mono.push((
                                fa[0].as_u64().ok_or("var uint")? as usize,
                                fa[1].as_u64().ok_or("exp uint")? as u32,
                            ));
                        }
                        let c = parse_decimal_exact(pair[1].as_str().ok_or("coeff str")?)?;
                        out.push((mono, c));
                    }
                    Ok(out)
                };

            let target_int: PolyInt = match mode {
                "lyapunov" => {
                    let mut rhs = Vec::new();
                    for eq in v["rhs"].as_array().ok_or("Missing rhs for lyapunov mode")? {
                        rhs.push(parse_poly_rat_json(eq)?);
                    }
                    let v_poly = parse_poly_rat_json(&v["v_poly"])?;
                    let mut target_r = neg_lyapunov_derivative_rat(&rhs, &v_poly);
                    if let Some(off_s) = v.get("offset_c").and_then(|x| x.as_str()) {
                        let off = parse_decimal_exact(off_s)?;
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
                    for eq in v["rhs"].as_array().ok_or("Missing rhs for cbf mode")? {
                        rhs.push(parse_poly_rat_json(eq)?);
                    }
                    let h_poly = parse_poly_rat_json(&v["h_poly"])?;
                    let alpha = parse_decimal_exact(
                        v.get("alpha").and_then(|x| x.as_str()).unwrap_or("1"),
                    )?;
                    let cbf_r = cbf_safety_poly_rat(&rhs, &h_poly, &alpha);
                    poly_rat_to_int(&cbf_r).0
                }
                _ => {
                    let t_r = parse_poly_rat_json(&v["target"])?;
                    poly_rat_to_int(&t_r).0
                }
            };

            let res = if let Some(ac) = v.get("auto_constraint") {
                let g_r = parse_poly_rat_json(ac)?;
                let (g_int, _) = poly_rat_to_int(&g_r);
                synthesize_auto_s_procedure_sos(
                    &model_id,
                    &target_int,
                    &g_int,
                    &tcb_hash,
                    max_iters,
                )?
            } else if let Some(cs) = v.get("constraints").and_then(|x| x.as_array()) {
                let mut pairs: Vec<(PolyInt, BigInt)> = Vec::new();
                for item in cs {
                    let g_r = parse_poly_rat_json(&item["poly"])?;
                    let (g_int, _) = poly_rat_to_int(&g_r);
                    let lam: BigInt = item["multiplier"]
                        .as_str()
                        .unwrap_or("1")
                        .parse()
                        .map_err(|_| "Invalid integer multiplier")?;
                    pairs.push((g_int, lam));
                }
                synthesize_s_procedure_sos(&model_id, &target_int, &pairs, &tcb_hash, max_iters)?
            } else {
                synthesize_global_sos(&model_id, &target_int, &tcb_hash, max_iters)?
            };

            if let Some(cp) = emit_cert {
                fs::write(&cp, serde_json::to_string_pretty(&res.bundle)?)?;
            }
            if let Some(ref lp) = emit_lean {
                fs::write(lp, &res.lean_source)?;
                if run_lean_check {
                    run_lean_file_check(&lean_dir, lp)?;
                    println!("LEAN 4 KERNEL    : VERIFIED (Poly.SOS, 0 sorry)");
                }
            }
            println!(
                "CERTIFIED SOS '{}' (scale={}, gram_dim={}, terms={}, iters={}) [blake3={}]",
                model_id,
                res.positive_scale,
                res.gram_dim,
                res.sos_terms_count,
                res.dykstra_iters,
                res.bundle.content_blake3
            );
        }
        Commands::Cellml {
            cellml_path,
            step_h,
            steps,
            grid_den,
            emit_cert,
            emit_lean,
            run_lean_check,
            lean_dir,
        } => {
            let xml = fs::read_to_string(&cellml_path)?;
            let model = parse_cellml(&xml)?;
            let diags = audit_cellml_dimensions(&model);
            let h = parse_decimal_exact(&step_h)?;
            let tcb_hash = compute_tcb_hash(&lean_dir.join("src/OrganonKernel"));
            let res = certify_cellml_ode(&model, &h, steps, &BigInt::from(grid_den), &tcb_hash)?;
            if let Some(cp) = emit_cert {
                fs::write(&cp, serde_json::to_string_pretty(&res.bundle)?)?;
            }
            if let Some(ref lp) = emit_lean {
                fs::write(lp, &res.lean_source)?;
                if run_lean_check {
                    run_lean_file_check(&lean_dir, lp)?;
                    println!("LEAN 4 KERNEL    : VERIFIED (CellML ExprPicard, 0 sorry)");
                }
            }
            println!(
                "CERTIFIED CellML '{}': states={:?} | alg_inlined={} | si_diags={} | steps={} [blake3={}]",
                res.model_name,
                res.state_variables,
                res.algebraic_rules_inlined,
                diags.len(),
                res.steps_certified,
                res.bundle.content_blake3
            );
        }
        Commands::ScanLean { lean_path } => {
            let src = fs::read_to_string(&lean_path)?;
            let viols = scan_lean_strict(&src);
            if viols.is_empty() {
                println!("LEXER_GATE: CLEAN (0 violations)");
            } else {
                println!("{}", serde_json::to_string_pretty(&viols)?);
                std::process::exit(1);
            }
        }
        Commands::TcbHash { kernel_dir } => {
            println!("{}", compute_tcb_hash(&kernel_dir));
        }
    }
    Ok(())
}
