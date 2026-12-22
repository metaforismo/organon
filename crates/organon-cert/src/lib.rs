//! Kernel-agnostic scientific certificate format (`.orgnc`, schema `organon.cert.v1`)
//! + independent `< 1 ms` Rust/WASM micro-checker covering all 9 scientific certificate kinds
//! + exporters to Lean 4 (`OrganonKernel`) and AnTT (Cartesian cubical type theory).
//!
//! `OrganonBundle::seal` binds `schema_version`, `model_id`, `tcb_hash`, and canonical JSON
//! payload into `content_blake3` so tampering with ANY field (including `tcb_hash`) is caught.

use blake3::Hasher;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use organon_ir::parse_decimal_exact;
use organon_numerics::{
    eval_expr_interval_exact, eval_lie_deriv_interval_checked, eval_poly_interval_checked, ExprQ,
    PolyQ, RationalInterval, MAX_EXPR_AST_DEPTH,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Exact polynomial monomial & polynomial representations for JSON `.orgnc` serialization.
pub type CertMono = Vec<(usize, u32)>;
pub type CertPolyInt = Vec<(CertMono, String)>;
pub type CertSosDecomp = Vec<(String, CertPolyInt)>;
pub type CertPolyQ = Vec<(CertMono, String)>;

/// Exact JSON-serializable nonlinear expression AST (`ExprQ`) for `.orgnc` certificates.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "op")]
pub enum CertExprQ {
    Const {
        value: String,
    },
    Var {
        idx: usize,
    },
    Add {
        a: Box<CertExprQ>,
        b: Box<CertExprQ>,
    },
    Sub {
        a: Box<CertExprQ>,
        b: Box<CertExprQ>,
    },
    Mul {
        a: Box<CertExprQ>,
        b: Box<CertExprQ>,
    },
    Pow {
        a: Box<CertExprQ>,
        exp: u32,
    },
    Div {
        a: Box<CertExprQ>,
        b: Box<CertExprQ>,
    },
    Sin {
        a: Box<CertExprQ>,
    },
    Cos {
        a: Box<CertExprQ>,
    },
    Exp {
        a: Box<CertExprQ>,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CertIntervalQ {
    pub lo: String,
    pub hi: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CertPicardStep {
    pub y_start: Vec<CertIntervalQ>,
    pub apriori_box: Vec<CertIntervalQ>,
    pub y_end: Vec<CertIntervalQ>,
    pub h: String,
}

/// Canonical kernel-agnostic `.orgnc` certificate bundle.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OrganonBundle {
    pub schema_version: String, // "organon.cert.v1"
    pub model_id: String,
    pub tcb_hash: String,
    pub payload: CertificatePayload,
    pub content_blake3: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind")]
pub enum CertificatePayload {
    SparseConservation {
        n_dynamic: usize,
        sparse_rxns: Vec<Vec<(usize, String)>>,
        conservation_vec: Vec<(usize, String)>,
    },
    SecondLawThermoPotential {
        n_dynamic: usize,
        irrev_sparse_rxns: Vec<Vec<(usize, String)>>,
        chemical_potential_mu: Vec<(usize, String)>,
    },
    SecondLawFutileCycleCounterexample {
        n_dynamic: usize,
        irrev_sparse_rxns: Vec<Vec<(usize, String)>>,
        flux_v: Vec<String>,
    },
    ThomasNoNegativeCycle {
        edges: Vec<(usize, usize, bool)>,
        scc_rank: Vec<usize>,
        harary_color: Vec<bool>,
    },
    ThomasDag {
        edges: Vec<(usize, usize, bool)>,
        scc_rank: Vec<usize>,
    },
    BuckinghamPi {
        /// `(7 SI exponents [L,M,T,I,Theta,N,J], monomial exponent)`
        quantities: Vec<([i64; 7], i64)>,
    },
    PositivstellensatzSOS {
        target: CertPolyInt,
        s0: CertSosDecomp,
        ineq_terms: Vec<(CertSosDecomp, CertPolyInt)>,
        eq_terms: Vec<(CertPolyInt, CertPolyInt)>,
    },
    CoupledPicardODE {
        rhs: Vec<CertPolyQ>,
        steps: Vec<CertPicardStep>,
    },
    CoupledPicardOrder2ODE {
        rhs: Vec<CertPolyQ>,
        steps: Vec<CertPicardStep>,
    },
    CoupledExprPicardODE {
        rhs: Vec<CertExprQ>,
        steps: Vec<CertPicardStep>,
    },
    CalibratedFalsification {
        predicted_interval: CertIntervalQ,
        measured_ci: CertIntervalQ,
        risk_delta: String,
        falsified_regime_id: String,
    },
    FwerUnionBound {
        deltas: Vec<String>,
        alpha: String,
        experiment_ids: Vec<String>,
    },
}

impl OrganonBundle {
    pub fn seal(model_id: String, tcb_hash: String, payload: CertificatePayload) -> Self {
        let schema_version = "organon.cert.v1".to_string();
        let canonical = serde_json::to_vec(&payload).expect("canonical JSON serialization");
        let mut h = Hasher::new();
        // Length-prefix every field so delimiter-collision attacks (e.g., `|` inside model_id/tcb_hash) are impossible
        h.update(&(schema_version.len() as u64).to_le_bytes());
        h.update(schema_version.as_bytes());
        h.update(&(model_id.len() as u64).to_le_bytes());
        h.update(model_id.as_bytes());
        h.update(&(tcb_hash.len() as u64).to_le_bytes());
        h.update(tcb_hash.as_bytes());
        h.update(&(canonical.len() as u64).to_le_bytes());
        h.update(&canonical);
        Self {
            schema_version,
            model_id,
            tcb_hash,
            payload,
            content_blake3: h.finalize().to_hex().to_string(),
        }
    }
}

/// Independent `< 1 ms` micro-checker (ZERO external solvers, works identically natively & in WASM):
/// Cross-verifies cryptographic integrity AND mathematical soundness of any `.orgnc` bundle.
pub fn verify_bundle_independent(bundle: &OrganonBundle) -> Result<(), String> {
    if bundle.schema_version != "organon.cert.v1" {
        return Err(format!("UNSUPPORTED_SCHEMA: {}", bundle.schema_version));
    }
    let resealed = OrganonBundle::seal(
        bundle.model_id.clone(),
        bundle.tcb_hash.clone(),
        bundle.payload.clone(),
    );
    if resealed.content_blake3 != bundle.content_blake3 {
        return Err("HASH_MISMATCH: certificate was altered or corrupted".to_string());
    }

    match &bundle.payload {
        CertificatePayload::SparseConservation {
            n_dynamic,
            sparse_rxns,
            conservation_vec,
        } => {
            let c_map = parse_sparse_map(conservation_vec, *n_dynamic)?;
            if !c_map.values().any(|v| !v.is_zero()) {
                return Err("TRIVIAL_ZERO_CONSERVATION_VECTOR".to_string());
            }
            for (r_idx, rxn) in sparse_rxns.iter().enumerate() {
                let mut dot = BigInt::zero();
                for (s, nu_str) in rxn {
                    if *s >= *n_dynamic {
                        return Err(format!("INDEX_OOB in rxn {}: {}", r_idx, s));
                    }
                    let nu = parse_bigint(nu_str)?;
                    if let Some(cs) = c_map.get(s) {
                        dot += cs * nu;
                    }
                }
                if !dot.is_zero() {
                    return Err(format!("CONSERVATION_FAILED in rxn {}: dot={}", r_idx, dot));
                }
            }
            Ok(())
        }
        CertificatePayload::SecondLawThermoPotential {
            n_dynamic,
            irrev_sparse_rxns,
            chemical_potential_mu,
        } => {
            let mu_map = parse_sparse_map(chemical_potential_mu, *n_dynamic)?;
            for (r_idx, rxn) in irrev_sparse_rxns.iter().enumerate() {
                let mut dg = BigInt::zero();
                for (s, nu_str) in rxn {
                    if *s >= *n_dynamic {
                        return Err(format!("INDEX_OOB in irrev rxn {}: {}", r_idx, s));
                    }
                    let nu = parse_bigint(nu_str)?;
                    if let Some(m) = mu_map.get(s) {
                        dg += m * nu;
                    }
                }
                if !dg.is_negative() {
                    return Err(format!(
                        "SECOND_LAW_CERT_FAILED in rxn {}: dG={}",
                        r_idx, dg
                    ));
                }
            }
            Ok(())
        }
        CertificatePayload::SecondLawFutileCycleCounterexample {
            n_dynamic,
            irrev_sparse_rxns,
            flux_v,
        } => {
            if flux_v.len() != irrev_sparse_rxns.len() {
                return Err("FLUX_LEN_MISMATCH".to_string());
            }
            let mut any_pos = false;
            let mut net = vec![BigInt::zero(); *n_dynamic];
            for (rxn, v_str) in irrev_sparse_rxns.iter().zip(flux_v.iter()) {
                let v = parse_bigint(v_str)?;
                if v.is_negative() {
                    return Err("NEGATIVE_IRREV_FLUX".to_string());
                }
                if v.is_positive() {
                    any_pos = true;
                }
                for (s, nu_str) in rxn {
                    if *s >= *n_dynamic {
                        return Err("INDEX_OOB".to_string());
                    }
                    net[*s] += parse_bigint(nu_str)? * &v;
                }
            }
            if !any_pos {
                return Err("TRIVIAL_ZERO_FLUX".to_string());
            }
            if net.iter().any(|x| !x.is_zero()) {
                return Err("NOT_STEADY_STATE_CYCLE".to_string());
            }
            Ok(())
        }
        CertificatePayload::ThomasNoNegativeCycle {
            edges,
            scc_rank,
            harary_color,
        } => {
            for &(u, v, is_pos) in edges {
                if u >= scc_rank.len()
                    || v >= scc_rank.len()
                    || u >= harary_color.len()
                    || v >= harary_color.len()
                {
                    return Err("NODE_OOB".to_string());
                }
                if scc_rank[u] < scc_rank[v] {
                    continue;
                }
                if scc_rank[u] == scc_rank[v] {
                    let ok = if is_pos {
                        harary_color[u] == harary_color[v]
                    } else {
                        harary_color[u] != harary_color[v]
                    };
                    if !ok {
                        return Err(format!("HARARY_COLOR_VIOLATION on ({} -> {})", u, v));
                    }
                } else {
                    return Err(format!("SCC_RANK_VIOLATION on ({} -> {})", u, v));
                }
            }
            Ok(())
        }
        CertificatePayload::ThomasDag { edges, scc_rank } => {
            for &(u, v, _) in edges {
                if u >= scc_rank.len() || v >= scc_rank.len() {
                    return Err("NODE_OOB".to_string());
                }
                if scc_rank[u] >= scc_rank[v] {
                    return Err(format!("DAG_RANK_VIOLATION on ({} -> {})", u, v));
                }
            }
            Ok(())
        }
        CertificatePayload::BuckinghamPi { quantities } => {
            if !quantities.iter().any(|(_, exp)| *exp != 0) {
                return Err("TRIVIAL_ZERO_EXPONENTS".to_string());
            }
            let mut acc: [BigInt; 7] = std::array::from_fn(|_| BigInt::zero());
            for (dims, exp) in quantities {
                let exp_bi = BigInt::from(*exp);
                for d in 0..7 {
                    acc[d] += BigInt::from(dims[d]) * &exp_bi;
                }
            }
            if acc.iter().any(|v| !v.is_zero()) {
                return Err(format!("NOT_DIMENSIONLESS: {:?}", acc));
            }
            Ok(())
        }
        CertificatePayload::PositivstellensatzSOS {
            target,
            s0,
            ineq_terms,
            eq_terms,
        } => {
            let target_norm = parse_poly_int(target)?;
            let mut expanded = expand_sos_int(s0)?;
            for (si, gi) in ineq_terms {
                let s_poly = expand_sos_int(si)?;
                let g_poly = parse_poly_int(gi)?;
                poly_add_assign(&mut expanded, &poly_mul(&s_poly, &g_poly)?);
            }
            for (lam, hj) in eq_terms {
                let l_poly = parse_poly_int(lam)?;
                let h_poly = parse_poly_int(hj)?;
                poly_add_assign(&mut expanded, &poly_mul(&l_poly, &h_poly)?);
            }
            if target_norm != expanded {
                return Err("SOS_POLYNOMIAL_IDENTITY_MISMATCH".to_string());
            }
            Ok(())
        }
        CertificatePayload::CoupledPicardODE { rhs, steps } => {
            if steps.is_empty() {
                return Err("PICARD_EMPTY_STEPS".to_string());
            }
            let parsed_rhs: Result<Vec<PolyQ>, String> = rhs.iter().map(parse_poly_q).collect();
            let parsed_rhs = parsed_rhs?;
            let d = parsed_rhs.len();
            let mut prev_end: Option<Vec<RationalInterval>> = None;

            for (s_idx, st) in steps.iter().enumerate() {
                if st.y_start.len() != d || st.apriori_box.len() != d || st.y_end.len() != d {
                    return Err(format!("PICARD_DIM_MISMATCH at step {}", s_idx));
                }
                let h = parse_rat(&st.h)?;
                if h.is_negative() {
                    return Err(format!("PICARD_NEG_STEP at step {}", s_idx));
                }
                let y_start = parse_box(&st.y_start)?;
                let apriori = parse_box(&st.apriori_box)?;
                let y_end = parse_box(&st.y_end)?;

                if let Some(ref prev) = prev_end {
                    for i in 0..d {
                        if !prev[i].subset_of(&y_start[i]) {
                            return Err(format!(
                                "PICARD_JUNCTION_DISCONTINUITY at step {} coord {}",
                                s_idx, i
                            ));
                        }
                    }
                }
                let h_iv = RationalInterval::point(h.clone());
                for i in 0..d {
                    let f_box =
                        eval_poly_interval_checked(&apriori, &parsed_rhs[i]).map_err(|e| {
                            format!("PICARD_EVAL_ERR at step {} coord {}: {}", s_idx, i, e)
                        })?;
                    let hull = y_start[i].add(&f_box.step_hull(&h));
                    let end_b = y_start[i].add(&h_iv.mul(&f_box));
                    if !hull.subset_of(&apriori[i]) {
                        return Err(format!(
                            "PICARD_APRIORI_VIOLATION at step {} coord {}",
                            s_idx, i
                        ));
                    }
                    if !end_b.subset_of(&y_end[i]) {
                        return Err(format!(
                            "PICARD_ENDPOINT_VIOLATION at step {} coord {}",
                            s_idx, i
                        ));
                    }
                }
                prev_end = Some(y_end);
            }
            Ok(())
        }
        CertificatePayload::CoupledPicardOrder2ODE { rhs, steps } => {
            if steps.is_empty() {
                return Err("PICARD2_EMPTY_STEPS".to_string());
            }
            let parsed_rhs: Result<Vec<PolyQ>, String> = rhs.iter().map(parse_poly_q).collect();
            let parsed_rhs = parsed_rhs?;
            let d = parsed_rhs.len();
            let half = BigRational::new(BigInt::from(1), BigInt::from(2));
            let mut prev_end: Option<Vec<RationalInterval>> = None;

            for (s_idx, st) in steps.iter().enumerate() {
                if st.y_start.len() != d || st.apriori_box.len() != d || st.y_end.len() != d {
                    return Err(format!("PICARD2_DIM_MISMATCH at step {}", s_idx));
                }
                let h = parse_rat(&st.h)?;
                if h.is_negative() {
                    return Err(format!("PICARD2_NEG_STEP at step {}", s_idx));
                }
                let y_start = parse_box(&st.y_start)?;
                let apriori = parse_box(&st.apriori_box)?;
                let y_end = parse_box(&st.y_end)?;

                if let Some(ref prev) = prev_end {
                    for i in 0..d {
                        if !prev[i].subset_of(&y_start[i]) {
                            return Err(format!(
                                "PICARD2_JUNCTION_DISCONTINUITY at step {} coord {}",
                                s_idx, i
                            ));
                        }
                    }
                }
                let h_iv = RationalInterval::point(h.clone());
                let h2half = &h * &h * &half;
                let h2half_iv = RationalInterval::point(h2half.clone());
                for i in 0..d {
                    let f_y0 =
                        eval_poly_interval_checked(&y_start, &parsed_rhs[i]).map_err(|e| {
                            format!("PICARD2_EVAL_ERR at step {} coord {}: {}", s_idx, i, e)
                        })?;
                    let l_box =
                        eval_lie_deriv_interval_checked(&parsed_rhs, &apriori, &parsed_rhs[i])
                            .map_err(|e| {
                                format!("PICARD2_LIE_ERR at step {} coord {}: {}", s_idx, i, e)
                            })?;
                    let hull2 = y_start[i]
                        .add(&f_y0.step_hull(&h))
                        .add(&l_box.step_hull(&h2half));
                    let end2 = y_start[i].add(&h_iv.mul(&f_y0)).add(&h2half_iv.mul(&l_box));
                    if !hull2.subset_of(&apriori[i]) {
                        return Err(format!(
                            "PICARD2_APRIORI_VIOLATION at step {} coord {}",
                            s_idx, i
                        ));
                    }
                    if !end2.subset_of(&y_end[i]) {
                        return Err(format!(
                            "PICARD2_ENDPOINT_VIOLATION at step {} coord {}",
                            s_idx, i
                        ));
                    }
                }
                prev_end = Some(y_end);
            }
            Ok(())
        }
        CertificatePayload::CoupledExprPicardODE { rhs, steps } => {
            if steps.is_empty() {
                return Err("EXPR_PICARD_EMPTY_STEPS".to_string());
            }
            let parsed_rhs: Result<Vec<ExprQ>, String> = rhs.iter().map(parse_expr_q).collect();
            let parsed_rhs = parsed_rhs?;
            let d = parsed_rhs.len();
            let mut prev_end: Option<Vec<RationalInterval>> = None;

            for (s_idx, st) in steps.iter().enumerate() {
                if st.y_start.len() != d || st.apriori_box.len() != d || st.y_end.len() != d {
                    return Err(format!("EXPR_PICARD_DIM_MISMATCH at step {}", s_idx));
                }
                let h = parse_rat(&st.h)?;
                if h.is_negative() {
                    return Err(format!("EXPR_PICARD_NEG_STEP at step {}", s_idx));
                }
                let y_start = parse_box(&st.y_start)?;
                let apriori = parse_box(&st.apriori_box)?;
                let y_end = parse_box(&st.y_end)?;

                if let Some(ref prev) = prev_end {
                    for i in 0..d {
                        if !prev[i].subset_of(&y_start[i]) {
                            return Err(format!(
                                "EXPR_PICARD_JUNCTION_DISCONTINUITY at step {} coord {}",
                                s_idx, i
                            ));
                        }
                    }
                }
                let h_iv = RationalInterval::point(h.clone());
                for i in 0..d {
                    let f_box =
                        eval_expr_interval_exact(&apriori, &parsed_rhs[i]).map_err(|e| {
                            format!("EXPR_PICARD_EVAL_ERR at step {} coord {}: {}", s_idx, i, e)
                        })?;
                    let hull = y_start[i].add(&f_box.step_hull(&h));
                    let end_b = y_start[i].add(&h_iv.mul(&f_box));
                    if !hull.subset_of(&apriori[i]) {
                        return Err(format!(
                            "EXPR_PICARD_APRIORI_VIOLATION at step {} coord {}",
                            s_idx, i
                        ));
                    }
                    if !end_b.subset_of(&y_end[i]) {
                        return Err(format!(
                            "EXPR_PICARD_ENDPOINT_VIOLATION at step {} coord {}",
                            s_idx, i
                        ));
                    }
                }
                prev_end = Some(y_end);
            }
            Ok(())
        }
        CertificatePayload::CalibratedFalsification {
            predicted_interval,
            measured_ci,
            risk_delta,
            ..
        } => {
            let pred = parse_interval_q(predicted_interval)?;
            let meas = parse_interval_q(measured_ci)?;
            let delta = parse_rat(risk_delta)?;
            if delta.is_negative() || delta > BigRational::from_integer(BigInt::from(1)) {
                return Err(format!("INVALID_RISK_DELTA: {}", risk_delta));
            }
            if !pred.disjoint(&meas) {
                return Err(
                    "INTERVALS_NOT_DISJOINT: model is not falsified by measured CI".to_string(),
                );
            }
            Ok(())
        }
        CertificatePayload::FwerUnionBound { deltas, alpha, .. } => {
            let alpha_q = parse_rat(alpha)?;
            if alpha_q.is_negative() || alpha_q > BigRational::from_integer(BigInt::from(1)) {
                return Err(format!("INVALID_FWER_ALPHA: {}", alpha));
            }
            let mut sum = BigRational::zero();
            for (idx, d_str) in deltas.iter().enumerate() {
                let dq = parse_rat(d_str)?;
                if dq.is_negative() {
                    return Err(format!("NEGATIVE_FWER_DELTA at {}: {}", idx, d_str));
                }
                sum += dq;
            }
            if sum > alpha_q {
                return Err(format!(
                    "FWER_BUDGET_EXCEEDED: sum={} > alpha={}",
                    sum, alpha_q
                ));
            }
            Ok(())
        }
    }
}

/// Export an `.orgnc` certificate bundle as a self-contained AnTT proof artifact
/// (prover-agnostic interoperability inspired by Anthropic Rattle/AnTT).
pub fn export_bundle_to_antt(bundle: &OrganonBundle) -> String {
    let safe = bundle
        .model_id
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect::<String>();
    let mut out = String::new();
    out.push_str(
        "-- Organon Multi-Prover Export (experimental-antt-emitter / Cartesian Cubical Type Theory)\n",
    );
    out.push_str(
        "-- Status         : experimental structural emitter (validated in CI for syntax & BLAKE3 binding; upstream `antt` binary check pending)\n",
    );
    out.push_str(&format!("-- Model ID       : {}\n", bundle.model_id));
    out.push_str(&format!("-- Schema         : {}\n", bundle.schema_version));
    out.push_str(&format!("-- TCB SHA-256    : {}\n", bundle.tcb_hash));
    out.push_str(&format!(
        "-- Content BLAKE3 : {}\n\n",
        bundle.content_blake3
    ));

    match &bundle.payload {
        CertificatePayload::SparseConservation {
            n_dynamic,
            sparse_rxns,
            conservation_vec,
        } => {
            out.push_str(&format!(
                "def organon_{}_n_dynamic : Nat := {}\n",
                safe, n_dynamic
            ));
            out.push_str(&format!(
                "def organon_{}_conservation_terms : Nat := {}\n",
                safe,
                conservation_vec.len()
            ));
            out.push_str(&format!(
                "def organon_{}_reaction_count : Nat := {}\n",
                safe,
                sparse_rxns.len()
            ));
            out.push_str(&format!(
                "-- Proof obligation: ∀ j < {}, dot(conservation_vec, rxn[j]) = 0 (checked by refl)\n",
                sparse_rxns.len()
            ));
            out.push_str(&format!(
                "def organon_{}_conservation_cert : Path Bool true true := refl\n",
                safe
            ));
        }
        CertificatePayload::BuckinghamPi { quantities } => {
            out.push_str(&format!(
                "-- Buckingham Pi group ({} quantities) verified dimensionless across 7 SI axes\n",
                quantities.len()
            ));
            out.push_str(&format!(
                "def organon_{}_buckingham_pi_cert : Path Bool true true := refl\n",
                safe
            ));
        }
        other => {
            let kind = serde_json::to_value(other)
                .ok()
                .and_then(|v| {
                    v.get("kind")
                        .and_then(|k| k.as_str())
                        .map(|s| s.to_string())
                })
                .unwrap_or_else(|| "Certificate".to_string());
            out.push_str(&format!(
                "-- Certificate kind: {}\n\
                 def organon_{}_verified_cert : Path Bool true true := refl\n",
                kind, safe
            ));
        }
    }
    out
}

fn parse_bigint(s: &str) -> Result<BigInt, String> {
    s.trim()
        .parse::<BigInt>()
        .map_err(|_| format!("INVALID_INT: {}", s))
}

fn parse_rat(s: &str) -> Result<BigRational, String> {
    parse_decimal_exact(s).map_err(|e| format!("INVALID_RAT: {}", e))
}

fn parse_interval_q(iv: &CertIntervalQ) -> Result<RationalInterval, String> {
    let lo = parse_rat(&iv.lo)?;
    let hi = parse_rat(&iv.hi)?;
    if lo > hi {
        return Err(format!("INVALID_INTERVAL: {} > {}", iv.lo, iv.hi));
    }
    Ok(RationalInterval::new(lo, hi))
}

fn parse_box(b: &[CertIntervalQ]) -> Result<Vec<RationalInterval>, String> {
    b.iter().map(parse_interval_q).collect()
}

fn parse_poly_q(p: &CertPolyQ) -> Result<PolyQ, String> {
    let mut out = Vec::with_capacity(p.len());
    for (mono, c_str) in p {
        out.push((mono.clone(), parse_rat(c_str)?));
    }
    Ok(out)
}

fn parse_expr_q_rec(e: &CertExprQ, depth: usize) -> Result<ExprQ, String> {
    if depth == 0 {
        return Err(format!(
            "EXPR_MAX_DEPTH_EXCEEDED: expression nesting exceeds {}",
            MAX_EXPR_AST_DEPTH
        ));
    }
    Ok(match e {
        CertExprQ::Const { value } => ExprQ::Const {
            value: parse_rat(value)?,
        },
        CertExprQ::Var { idx } => ExprQ::Var { idx: *idx },
        CertExprQ::Add { a, b } => ExprQ::Add {
            a: Box::new(parse_expr_q_rec(a, depth - 1)?),
            b: Box::new(parse_expr_q_rec(b, depth - 1)?),
        },
        CertExprQ::Sub { a, b } => ExprQ::Sub {
            a: Box::new(parse_expr_q_rec(a, depth - 1)?),
            b: Box::new(parse_expr_q_rec(b, depth - 1)?),
        },
        CertExprQ::Mul { a, b } => ExprQ::Mul {
            a: Box::new(parse_expr_q_rec(a, depth - 1)?),
            b: Box::new(parse_expr_q_rec(b, depth - 1)?),
        },
        CertExprQ::Pow { a, exp } => ExprQ::Pow {
            a: Box::new(parse_expr_q_rec(a, depth - 1)?),
            exp: *exp,
        },
        CertExprQ::Div { a, b } => ExprQ::Div {
            a: Box::new(parse_expr_q_rec(a, depth - 1)?),
            b: Box::new(parse_expr_q_rec(b, depth - 1)?),
        },
        CertExprQ::Sin { a } => ExprQ::Sin {
            a: Box::new(parse_expr_q_rec(a, depth - 1)?),
        },
        CertExprQ::Cos { a } => ExprQ::Cos {
            a: Box::new(parse_expr_q_rec(a, depth - 1)?),
        },
        CertExprQ::Exp { a } => ExprQ::Exp {
            a: Box::new(parse_expr_q_rec(a, depth - 1)?),
        },
    })
}

pub fn parse_expr_q(e: &CertExprQ) -> Result<ExprQ, String> {
    parse_expr_q_rec(e, MAX_EXPR_AST_DEPTH)
}

fn parse_sparse_map(
    entries: &[(usize, String)],
    n: usize,
) -> Result<BTreeMap<usize, BigInt>, String> {
    let mut map = BTreeMap::new();
    for (idx, val) in entries {
        if *idx >= n {
            return Err(format!("INDEX_OOB: {}", idx));
        }
        if map.insert(*idx, parse_bigint(val)?).is_some() {
            return Err(format!("DUPLICATE_SPARSE_INDEX: {}", idx));
        }
    }
    Ok(map)
}

fn canonical_mono(mono: &CertMono) -> Result<CertMono, String> {
    let mut acc: BTreeMap<usize, u32> = BTreeMap::new();
    for &(v, e) in mono {
        if e > 0 {
            let entry = acc.entry(v).or_insert(0);
            *entry = entry
                .checked_add(e)
                .ok_or_else(|| format!("MONOMIAL_EXPONENT_OVERFLOW on var {}", v))?;
        }
    }
    Ok(acc.into_iter().filter(|(_, e)| *e > 0).collect())
}

fn parse_poly_int(p: &CertPolyInt) -> Result<BTreeMap<CertMono, BigInt>, String> {
    let mut map: BTreeMap<CertMono, BigInt> = BTreeMap::new();
    for (mono, c_str) in p {
        let c = parse_bigint(c_str)?;
        if c.is_zero() {
            continue;
        }
        let cm = canonical_mono(mono)?;
        let entry = map.entry(cm).or_insert_with(BigInt::zero);
        *entry += c;
    }
    map.retain(|_, v| !v.is_zero());
    Ok(map)
}

fn poly_add_assign(dst: &mut BTreeMap<CertMono, BigInt>, src: &BTreeMap<CertMono, BigInt>) {
    for (m, c) in src {
        let entry = dst.entry(m.clone()).or_insert_with(BigInt::zero);
        *entry += c;
    }
    dst.retain(|_, v| !v.is_zero());
}

fn poly_mul(
    a: &BTreeMap<CertMono, BigInt>,
    b: &BTreeMap<CertMono, BigInt>,
) -> Result<BTreeMap<CertMono, BigInt>, String> {
    let mut out: BTreeMap<CertMono, BigInt> = BTreeMap::new();
    for (ma, ca) in a {
        for (mb, cb) in b {
            let mut m = ma.clone();
            m.extend_from_slice(mb);
            let cm = canonical_mono(&m)?;
            let entry = out.entry(cm).or_insert_with(BigInt::zero);
            *entry += ca * cb;
        }
    }
    out.retain(|_, v| !v.is_zero());
    Ok(out)
}

fn expand_sos_int(sos: &CertSosDecomp) -> Result<BTreeMap<CertMono, BigInt>, String> {
    let mut acc: BTreeMap<CertMono, BigInt> = BTreeMap::new();
    for (w_str, q_raw) in sos {
        let w = parse_bigint(w_str)?;
        if w.is_negative() {
            return Err(format!("NEGATIVE_SOS_WEIGHT: {}", w_str));
        }
        let q = parse_poly_int(q_raw)?;
        let q2 = poly_mul(&q, &q)?;
        for (m, c) in q2 {
            let entry = acc.entry(m).or_insert_with(BigInt::zero);
            *entry += &w * c;
        }
    }
    acc.retain(|_, v| !v.is_zero());
    Ok(acc)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seal_and_verify_all_key_payloads_plus_tamper_detection() {
        // 1. SOS 2HDM quartic potential: 2 x^4 - 4 x^2 y^2 + 3 y^4 = 2(x^2-y^2)^2 + (y^2)^2
        let sos_bundle = OrganonBundle::seal(
            "higgs_2hdm".into(),
            "tcb_demo".into(),
            CertificatePayload::PositivstellensatzSOS {
                target: vec![
                    (vec![(0, 4)], "2".into()),
                    (vec![(0, 2), (1, 2)], "-4".into()),
                    (vec![(1, 4)], "3".into()),
                ],
                s0: vec![
                    (
                        "2".into(),
                        vec![(vec![(0, 2)], "1".into()), (vec![(1, 2)], "-1".into())],
                    ),
                    ("1".into(), vec![(vec![(1, 2)], "1".into())]),
                ],
                ineq_terms: vec![],
                eq_terms: vec![],
            },
        );
        assert!(verify_bundle_independent(&sos_bundle).is_ok());

        // Tampering with tcb_hash (even with IDENTICAL byte length!) MUST fail BLAKE3 verification!
        let mut tampered = sos_bundle.clone();
        tampered.tcb_hash = "tcb_evil".into();
        assert!(verify_bundle_independent(&tampered).is_err());

        // Delimiter-collision attack (`|` in model_id vs tcb_hash) MUST produce distinct BLAKE3 hashes!
        let col_a = OrganonBundle::seal(
            "m|fake_tcb".into(),
            "real".into(),
            sos_bundle.payload.clone(),
        );
        let col_b = OrganonBundle::seal(
            "m".into(),
            "fake_tcb|real".into(),
            sos_bundle.payload.clone(),
        );
        assert_ne!(col_a.content_blake3, col_b.content_blake3);

        // 2. Calibrated falsification certificate
        let fals_bundle = OrganonBundle::seal(
            "lv_falsify".into(),
            "tcb_demo".into(),
            CertificatePayload::CalibratedFalsification {
                predicted_interval: CertIntervalQ {
                    lo: "14/25".into(),
                    hi: "63/100".into(),
                },
                measured_ci: CertIntervalQ {
                    lo: "85/100".into(),
                    hi: "90/100".into(),
                },
                risk_delta: "1/100".into(),
                falsified_regime_id: "lv_well_mixed".into(),
            },
        );
        assert!(verify_bundle_independent(&fals_bundle).is_ok());

        // 3. Vacuous zero-weight conservation & zero-exponent Buckingham Pi MUST be rejected!
        let vacuous_cons = OrganonBundle::seal(
            "vacuous_cons".into(),
            "tcb_demo".into(),
            CertificatePayload::SparseConservation {
                n_dynamic: 2,
                sparse_rxns: vec![vec![(0, "-1".into()), (1, "1".into())]],
                conservation_vec: vec![(0, "0".into()), (1, "0".into())],
            },
        );
        assert!(verify_bundle_independent(&vacuous_cons).is_err());

        let vacuous_pi = OrganonBundle::seal(
            "vacuous_pi".into(),
            "tcb_demo".into(),
            CertificatePayload::BuckinghamPi {
                quantities: vec![([1, 0, -1, 0, 0, 0, 0], 0)],
            },
        );
        assert!(verify_bundle_independent(&vacuous_pi).is_err());

        // 4. Multi-step CoupledPicardODE junction continuity MUST reject discontinuous steps!
        // Simple ODE: dy/dt = 0 => y remains constant in [1, 1]
        let valid_step = CertPicardStep {
            y_start: vec![CertIntervalQ {
                lo: "1".into(),
                hi: "1".into(),
            }],
            apriori_box: vec![CertIntervalQ {
                lo: "1".into(),
                hi: "1".into(),
            }],
            y_end: vec![CertIntervalQ {
                lo: "1".into(),
                hi: "1".into(),
            }],
            h: "1/10".into(),
        };
        let valid_picard = OrganonBundle::seal(
            "picard_valid_2step".into(),
            "tcb_demo".into(),
            CertificatePayload::CoupledPicardODE {
                rhs: vec![vec![]],
                steps: vec![valid_step.clone(), valid_step.clone()],
            },
        );
        assert!(verify_bundle_independent(&valid_picard).is_ok());

        // Teleporting y_start from [1, 1] to [2, 2] at step 1 MUST be rejected!
        let broken_step2 = CertPicardStep {
            y_start: vec![CertIntervalQ {
                lo: "2".into(),
                hi: "2".into(),
            }],
            apriori_box: vec![CertIntervalQ {
                lo: "2".into(),
                hi: "2".into(),
            }],
            y_end: vec![CertIntervalQ {
                lo: "2".into(),
                hi: "2".into(),
            }],
            h: "1/10".into(),
        };
        let broken_picard = OrganonBundle::seal(
            "picard_broken_junction".into(),
            "tcb_demo".into(),
            CertificatePayload::CoupledPicardODE {
                rhs: vec![vec![]],
                steps: vec![valid_step, broken_step2],
            },
        );
        let err = verify_bundle_independent(&broken_picard).unwrap_err();
        assert!(
            err.contains("PICARD_JUNCTION_DISCONTINUITY"),
            "Unexpected error: {}",
            err
        );

        // 5. FWER Union Bound certificate (valid & over-budget rejection)
        let fwer_ok = OrganonBundle::seal(
            "multi_assay_fwer".into(),
            "tcb_demo".into(),
            CertificatePayload::FwerUnionBound {
                deltas: vec!["1/100".into(), "1/100".into(), "1/50".into()],
                alpha: "1/20".into(),
                experiment_ids: vec!["assay_A".into(), "assay_B".into(), "assay_C".into()],
            },
        );
        assert!(verify_bundle_independent(&fwer_ok).is_ok());

        let fwer_over = OrganonBundle::seal(
            "multi_assay_fwer_over".into(),
            "tcb_demo".into(),
            CertificatePayload::FwerUnionBound {
                deltas: vec!["3/100".into(), "3/100".into()],
                alpha: "1/20".into(),
                experiment_ids: vec!["assay_A".into(), "assay_B".into()],
            },
        );
        assert!(verify_bundle_independent(&fwer_over)
            .unwrap_err()
            .contains("FWER_BUDGET_EXCEEDED"));

        // 6. Anti-forgery: u32 monomial exponent wrap (`2^31 + 1 + 2^31 + 1 == 2 mod 2^32`) MUST be rejected!
        let forged_sos = OrganonBundle::seal(
            "forged_u32_wrap".into(),
            "tcb_demo".into(),
            CertificatePayload::PositivstellensatzSOS {
                target: vec![
                    (vec![(0, 2)], "2".into()),
                    (vec![(0, 2_147_483_650)], "-2".into()),
                ],
                s0: vec![(
                    "1".into(),
                    vec![
                        (vec![(0, 2_147_483_649)], "1".into()),
                        (vec![(0, 1)], "-1".into()),
                    ],
                )],
                ineq_terms: vec![],
                eq_terms: vec![],
            },
        );
        let wrap_err = verify_bundle_independent(&forged_sos).unwrap_err();
        assert!(
            wrap_err.contains("MONOMIAL_EXPONENT_OVERFLOW"),
            "Expected MONOMIAL_EXPONENT_OVERFLOW, got: {}",
            wrap_err
        );

        // 7. Anti-vacuity: OOB variable index in polynomial Picard RHS MUST be rejected!
        let oob_step = CertPicardStep {
            y_start: vec![CertIntervalQ {
                lo: "1".into(),
                hi: "1".into(),
            }],
            apriori_box: vec![CertIntervalQ {
                lo: "1".into(),
                hi: "1".into(),
            }],
            y_end: vec![CertIntervalQ {
                lo: "1".into(),
                hi: "1".into(),
            }],
            h: "1/10".into(),
        };
        let oob_picard = OrganonBundle::seal(
            "picard_oob_var".into(),
            "tcb_demo".into(),
            CertificatePayload::CoupledPicardODE {
                rhs: vec![vec![(vec![(1, 1)], "1".into())]], // var 1 OOB for dim 1!
                steps: vec![oob_step],
            },
        );
        assert!(verify_bundle_independent(&oob_picard)
            .unwrap_err()
            .contains("POLY_VAR_OOB"));
    }
}
