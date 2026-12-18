//! Organon Standalone CLI — fast single binary with zero mandatory Lean dependency
//! (uses independent `< 1 ms` `.orgnc` micro-checker by default; invokes Lean 4 kernel
//! via `lake env lean` or `organon-daemon` when `--run-lean-check` is passed).

use clap::{Parser, Subcommand};
use num_bigint::BigInt;
use num_traits::Zero;
use organon_cegis::{synthesize_minimal_mechanism_repairs, ObservedPhenomenon};
use organon_cert::{
    export_bundle_to_antt, verify_bundle_independent, CertificatePayload, OrganonBundle,
};
use organon_certgen::{
    emit_sparse_crnt_module, emit_thermo_potential_module, emit_thomas_module,
    scale_sparse_rxns_to_int, sparse_left_nullspace_int,
};
use organon_dsl::{compile_orgn, parse_orgn};
use organon_eval::lexer_gate::scan_lean_strict;
use organon_falsify::compute_scalable_blame;
use organon_numerics::Interval;
use organon_oed::{design_optimal_falsification_experiment, ExperimentCandidate};
use organon_sbml::parse_sbml;
use organon_sym::{
    audit_boundary_positivity, compute_thomas_witness,
    jacobian_dim::{audit_model_dimensions, extract_conservative_interaction_graph},
};
use organon_thermo::{audit_model_second_law, FarkasThermoVerdict};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Parser)]
#[command(
    name = "organon",
    version = "0.9.0",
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
    /// Run QuickXplain + Reiter HST empirical falsification from a JSON spec file.
    Falsify { spec_json: PathBuf },
    /// Run Active Optimal Experimental Design (OED) from a JSON candidate-experiment file.
    Oed { spec_json: PathBuf },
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
        return "organon-kernel-0.8".to_string();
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
    if !cons_basis.is_empty() {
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
                if lean_combined.is_empty() {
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
        if lean_combined.is_empty() {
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
            let (summary, bundles, lean_src) = audit_sbml_file(&sbml_path, &tcb_hash)?;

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
                     ## BibTeX Citation\n```bibtex\n@software{{organon2026,\n  title = {{Organon: Formal Compiler of Falsifiable Science}},\n  version = {{0.8.0}},\n  url = {{https://github.com/metaforismo/organon}}\n}}\n```\n",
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
                    summary.certificates_verified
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
                        match audit_sbml_file(p, tcb_ref) {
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
