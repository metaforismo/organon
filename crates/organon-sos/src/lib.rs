//! Automatic Sum-of-Squares (SOS) & Positivstellensatz Certificate Synthesizer
//! (untrusted high-speed Rust oracle targeting `OrganonKernel.Poly.SOS` + `.orgnc`).
//!
//! Pipeline:
//!   1. Newton-polytope / facial-reduction monomial basis construction.
//!   2. Dykstra alternating projections between the affine polynomial-coefficient subspace
//!      and the positive semidefinite cone `S_+^k` (via cyclic Jacobi eigendecomposition).
//!   3. Exact `BigRational` rounding + exact affine residual repair + exact pivoted `LDL^T`.
//!   4. Integer denominator clearing into `S * target(x) = sum_r w_r * q_r(x)^2 + sum_i s_i(x) g_i(x)`.
//!   5. Immediate independent cross-verification via `organon_cert::verify_bundle_independent`.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{FromPrimitive, One, Signed, ToPrimitive, Zero};
use organon_cert::{
    verify_bundle_independent, CertMono, CertPolyInt, CertSosDecomp, CertificatePayload,
    OrganonBundle,
};
use organon_certgen::emit_sos_module;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Sparse multivariate polynomial over exact integers: `[(monomial, coeff)]`.
pub type PolyInt = Vec<(CertMono, BigInt)>;
/// Sparse multivariate polynomial over exact rationals: `[(monomial, coeff)]`.
pub type PolyRat = Vec<(CertMono, BigRational)>;

/// Result of automatic SOS / Positivstellensatz synthesis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SosSynthesisResult {
    pub model_id: String,
    /// Strictly positive integer multiplier `S > 0` such that `S * target = expand(cert)`.
    pub positive_scale: String,
    pub gram_dim: usize,
    pub sos_terms_count: usize,
    pub dykstra_iters: usize,
    pub bundle: OrganonBundle,
    pub lean_source: String,
}

/// Refutation witness when `target(x)` attains a strictly negative value.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SosRefutationWitness {
    pub point: Vec<i64>,
    pub value: String,
}

/// Checked canonicalization of a monomial (rejects `u32` exponent overflow).
pub fn checked_canonical_mono(mono: &[(usize, u32)]) -> Result<CertMono, String> {
    let mut map: BTreeMap<usize, u32> = BTreeMap::new();
    for &(v, e) in mono {
        if e > 0 {
            let entry = map.entry(v).or_insert(0);
            *entry = entry
                .checked_add(e)
                .ok_or_else(|| format!("MONOMIAL_EXPONENT_OVERFLOW on var {}", v))?;
        }
    }
    Ok(map.into_iter().filter(|(_, e)| *e > 0).collect())
}

/// Canonicalize a monomial (merge duplicate variables, sort by var index, drop zero exponents).
pub fn canonical_mono(mono: &[(usize, u32)]) -> CertMono {
    checked_canonical_mono(mono).expect("Monomial exponent overflow in organon-sos")
}

/// Checked product of two monomials (rejects `u32` exponent overflow).
pub fn checked_mul_mono(a: &[(usize, u32)], b: &[(usize, u32)]) -> Result<CertMono, String> {
    let mut map: BTreeMap<usize, u32> = BTreeMap::new();
    for &(v, e) in a.iter().chain(b.iter()) {
        if e > 0 {
            let entry = map.entry(v).or_insert(0);
            *entry = entry
                .checked_add(e)
                .ok_or_else(|| format!("MONOMIAL_EXPONENT_OVERFLOW on var {}", v))?;
        }
    }
    Ok(map.into_iter().filter(|(_, e)| *e > 0).collect())
}

/// Multiply two monomials.
pub fn mul_mono(a: &[(usize, u32)], b: &[(usize, u32)]) -> CertMono {
    checked_mul_mono(a, b).expect("Monomial exponent overflow in organon-sos")
}

/// Normalize an integer polynomial into a canonical map.
pub fn normalize_poly_int(p: &PolyInt) -> BTreeMap<CertMono, BigInt> {
    let mut out: BTreeMap<CertMono, BigInt> = BTreeMap::new();
    for (m, c) in p {
        if c.is_zero() {
            continue;
        }
        let cm = canonical_mono(m);
        *out.entry(cm).or_insert_with(BigInt::zero) += c;
    }
    out.retain(|_, v| !v.is_zero());
    out
}

/// Scale a rational polynomial into an exact integer polynomial with positive integer LCM scale.
pub fn poly_rat_to_int(p: &PolyRat) -> (PolyInt, BigInt) {
    let mut lcm_den = BigInt::one();
    for (_, q) in p {
        lcm_den = lcm_den.lcm(q.denom());
    }
    let mut map: BTreeMap<CertMono, BigInt> = BTreeMap::new();
    for (m, q) in p {
        if q.is_zero() {
            continue;
        }
        let c = q.numer() * (&lcm_den / q.denom());
        *map.entry(canonical_mono(m)).or_insert_with(BigInt::zero) += c;
    }
    map.retain(|_, v| !v.is_zero());
    (map.into_iter().collect(), lcm_den)
}

/// Exact symbolic partial derivative `∂p/∂x_v` of a rational polynomial.
pub fn deriv_poly_rat(v: usize, p: &PolyRat) -> PolyRat {
    let mut map: BTreeMap<CertMono, BigRational> = BTreeMap::new();
    for (m, c) in p {
        let cm = canonical_mono(m);
        if let Some(&e) = cm.iter().find(|(u, _)| *u == v).map(|(_, e)| e) {
            if e > 0 {
                let mut dm = Vec::with_capacity(cm.len());
                for &(u, eu) in &cm {
                    if u == v {
                        if eu > 1 {
                            dm.push((u, eu - 1));
                        }
                    } else {
                        dm.push((u, eu));
                    }
                }
                let coeff = c * BigRational::from_integer(BigInt::from(e));
                *map.entry(dm).or_insert_with(BigRational::zero) += coeff;
            }
        }
    }
    map.retain(|_, v| !v.is_zero());
    map.into_iter().collect()
}

/// Multiply two rational polynomials.
pub fn mul_poly_rat(a: &PolyRat, b: &PolyRat) -> PolyRat {
    let mut map: BTreeMap<CertMono, BigRational> = BTreeMap::new();
    for (ma, ca) in a {
        for (mb, cb) in b {
            let m = mul_mono(ma, mb);
            *map.entry(m).or_insert_with(BigRational::zero) += ca * cb;
        }
    }
    map.retain(|_, v| !v.is_zero());
    map.into_iter().collect()
}

/// Add two rational polynomials: `a + s * b`.
pub fn add_scaled_poly_rat(
    a: &[(CertMono, BigRational)],
    s: &BigRational,
    b: &[(CertMono, BigRational)],
) -> PolyRat {
    let mut map: BTreeMap<CertMono, BigRational> = BTreeMap::new();
    for (m, c) in a {
        *map.entry(canonical_mono(m))
            .or_insert_with(BigRational::zero) += c;
    }
    for (m, c) in b {
        *map.entry(canonical_mono(m))
            .or_insert_with(BigRational::zero) += s * c;
    }
    map.retain(|_, v| !v.is_zero());
    map.into_iter().collect()
}

/// Compute exact symbolic Lie derivative `L_f V(x) = ∑_i (∂V/∂x_i) · f_i(x)`.
/// Validates that `v_poly` references only state variables `0..rhs.len()`.
pub fn lie_derivative_rat(rhs: &[PolyRat], v_poly: &PolyRat) -> PolyRat {
    let d = rhs.len();
    for (m, c) in v_poly {
        if !c.is_zero() {
            for &(v, e) in m {
                assert!(
                    e == 0 || v < d,
                    "Lie derivative variable index {} >= ODE dimension {}",
                    v,
                    d
                );
            }
        }
    }
    let mut acc: PolyRat = Vec::new();
    let one = BigRational::one();
    for (i, fi) in rhs.iter().enumerate() {
        let dv = deriv_poly_rat(i, v_poly);
        if dv.is_empty() || fi.is_empty() {
            continue;
        }
        let prod = mul_poly_rat(&dv, fi);
        acc = add_scaled_poly_rat(&acc, &one, &prod);
    }
    acc
}

/// Compute `neg_vdot = -L_f V(x)` for global Lyapunov stability (`V̇ ≤ 0 ⟺ -V̇ ≥ 0`).
pub fn neg_lyapunov_derivative_rat(rhs: &[PolyRat], v_poly: &PolyRat) -> PolyRat {
    let vdot = lie_derivative_rat(rhs, v_poly);
    let neg_one = -BigRational::one();
    add_scaled_poly_rat(&[], &neg_one, &vdot)
}

/// Compute Control Barrier Function (CBF) safety polynomial `ḣ(x) + α · h(x) ≥ 0`.
pub fn cbf_safety_poly_rat(rhs: &[PolyRat], h_poly: &PolyRat, alpha: &BigRational) -> PolyRat {
    let hdot = lie_derivative_rat(rhs, h_poly);
    add_scaled_poly_rat(&hdot, alpha, h_poly)
}

/// Evaluate an integer polynomial at an integer point (for counterexample refutation).
pub fn eval_poly_int(p: &BTreeMap<CertMono, BigInt>, x: &[i64]) -> BigInt {
    let mut acc = BigInt::zero();
    for (m, c) in p {
        let mut mv = BigInt::one();
        for &(v, e) in m {
            let xv = BigInt::from(*x.get(v).unwrap_or(&0));
            mv *= xv.pow(e);
        }
        acc += c * mv;
    }
    acc
}

/// Fast heuristic refutation search for a witness point `x` where `p(x) < 0`.
pub fn find_negative_witness(target: &PolyInt) -> Option<SosRefutationWitness> {
    let p = normalize_poly_int(target);
    let n_vars = p
        .keys()
        .flat_map(|m| m.iter().map(|&(v, _)| v + 1))
        .max()
        .unwrap_or(0);
    if n_vars == 0 {
        let val = eval_poly_int(&p, &[]);
        return if val.is_negative() {
            Some(SosRefutationWitness {
                point: vec![],
                value: val.to_string(),
            })
        } else {
            None
        };
    }

    // 1. Axis & coordinate-pair probes (`±1, ±2, ±5, ±10`)
    for mag in [1i64, 2, 5, 10] {
        for v in 0..n_vars {
            for s in [1, -1] {
                let mut pt = vec![0i64; n_vars];
                pt[v] = s * mag;
                let val = eval_poly_int(&p, &pt);
                if val.is_negative() {
                    return Some(SosRefutationWitness {
                        point: pt,
                        value: val.to_string(),
                    });
                }
            }
        }
        for u in 0..n_vars {
            for v in (u + 1)..n_vars {
                for su in [1, -1] {
                    for sv in [1, -1] {
                        let mut pt = vec![0i64; n_vars];
                        pt[u] = su * mag;
                        pt[v] = sv * mag;
                        let val = eval_poly_int(&p, &pt);
                        if val.is_negative() {
                            return Some(SosRefutationWitness {
                                point: pt,
                                value: val.to_string(),
                            });
                        }
                    }
                }
            }
        }
    }

    // 2. Small grid search when n_vars <= 4
    if n_vars <= 4 {
        let vals = [-2i64, -1, 0, 1, 2];
        let total = vals.len().pow(n_vars as u32);
        for idx in 0..total {
            let mut rem = idx;
            let mut pt = vec![0i64; n_vars];
            for slot in &mut pt {
                *slot = vals[rem % vals.len()];
                rem /= vals.len();
            }
            let val = eval_poly_int(&p, &pt);
            if val.is_negative() {
                return Some(SosRefutationWitness {
                    point: pt,
                    value: val.to_string(),
                });
            }
        }
    }
    None
}

/// Build a Newton-polytope-pruned monomial basis for an SOS representation of `target`.
fn build_monomial_basis(target: &BTreeMap<CertMono, BigInt>) -> Result<Vec<CertMono>, String> {
    if target.is_empty() {
        return Ok(vec![]);
    }
    let mut n_vars = 0usize;
    let mut max_total_deg = 0u32;
    let mut max_var_deg: BTreeMap<usize, u32> = BTreeMap::new();
    let mut min_var_deg: BTreeMap<usize, u32> = BTreeMap::new();

    for m in target.keys() {
        let mut tot = 0u32;
        for &(v, e) in m {
            n_vars = n_vars.max(v + 1);
            tot += e;
            let mx = max_var_deg.entry(v).or_insert(0);
            *mx = (*mx).max(e);
        }
        max_total_deg = max_total_deg.max(tot);
    }
    if (max_total_deg & 1) != 0 {
        return Err(format!(
            "Odd-degree polynomial (deg={}) cannot be globally SOS",
            max_total_deg
        ));
    }
    for v in 0..n_vars {
        let mn = target
            .keys()
            .map(|m| {
                m.iter()
                    .find(|(u, _)| *u == v)
                    .map(|(_, e)| *e)
                    .unwrap_or(0)
            })
            .min()
            .unwrap_or(0);
        min_var_deg.insert(v, mn);
    }

    let half_deg = max_total_deg / 2;
    let mut basis = Vec::new();
    let mut cur = vec![0u32; n_vars];

    fn rec(
        v: usize,
        n_vars: usize,
        rem_deg: u32,
        min_deg: &BTreeMap<usize, u32>,
        max_deg: &BTreeMap<usize, u32>,
        cur: &mut [u32],
        out: &mut Vec<CertMono>,
    ) {
        if v == n_vars {
            let mono: CertMono = cur
                .iter()
                .enumerate()
                .filter(|(_, &e)| e > 0)
                .map(|(i, &e)| (i, e))
                .collect();
            out.push(mono);
            return;
        }
        let lo = min_deg.get(&v).copied().unwrap_or(0).div_ceil(2);
        let hi = (max_deg.get(&v).copied().unwrap_or(0) / 2).min(rem_deg);
        for e in lo..=hi {
            cur[v] = e;
            rec(v + 1, n_vars, rem_deg - e, min_deg, max_deg, cur, out);
        }
        cur[v] = 0;
    }

    rec(
        0,
        n_vars,
        half_deg,
        &min_var_deg,
        &max_var_deg,
        &mut cur,
        &mut basis,
    );

    // Sound iterative facial reduction: drop a basis monomial `m` ONLY when `2*m` is absent from
    // `target` AND has no other pairwise representation `(i, j)` in `active` (strictly extreme).
    let mut active = basis;

    // General iterative facial reduction: if a basis monomial `m` has `2*m` equal to a monomial
    // that has NO other pair `(i, j)` (`i != j`) summing to `2*m` AND `target[2*m] == 0`,
    // then `Q_{mm} = 0` is forced, so `m` can be safely removed!
    loop {
        let k = active.len();
        let mut counts: BTreeMap<CertMono, usize> = BTreeMap::new();
        for i in 0..k {
            for j in 0..k {
                *counts.entry(mul_mono(&active[i], &active[j])).or_insert(0) += 1;
            }
        }
        let mut removed = false;
        let mut next = Vec::with_capacity(k);
        for m in &active {
            let sq = mul_mono(m, m);
            let cnt = counts.get(&sq).copied().unwrap_or(0);
            let has_target = target.contains_key(&sq);
            if cnt == 1 && !has_target {
                removed = true;
            } else {
                next.push(m.clone());
            }
        }
        active = next;
        if !removed {
            break;
        }
    }

    Ok(active)
}

/// Cyclic Jacobi symmetric eigendecomposition: returns `(eigenvalues, eigenvectors_row_major)`
/// where column `j` of `v` (`v[i * n + j]`) is the eigenvector for `eigenvalues[j]`.
fn jacobi_symmetric_eigen(a_in: &[f64], n: usize) -> (Vec<f64>, Vec<f64>) {
    let mut a = a_in.to_vec();
    let mut v = vec![0.0; n * n];
    for i in 0..n {
        v[i * n + i] = 1.0;
    }
    if n <= 1 {
        let evals = if n == 1 { vec![a[0]] } else { vec![] };
        return (evals, v);
    }

    for _sweep in 0..64 {
        let mut max_off = 0.0f64;
        for p in 0..n {
            for q in (p + 1)..n {
                max_off = max_off.max(a[p * n + q].abs());
            }
        }
        if max_off < 1e-14 {
            break;
        }
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p * n + q];
                if apq.abs() < 1e-15 {
                    continue;
                }
                let app = a[p * n + p];
                let aqq = a[q * n + q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;

                a[p * n + p] = app - t * apq;
                a[q * n + q] = aqq + t * apq;
                a[p * n + q] = 0.0;
                a[q * n + p] = 0.0;

                for r in 0..n {
                    if r != p && r != q {
                        let arp = a[r * n + p];
                        let arq = a[r * n + q];
                        let nrp = c * arp - s * arq;
                        let nrq = s * arp + c * arq;
                        a[r * n + p] = nrp;
                        a[p * n + r] = nrp;
                        a[r * n + q] = nrq;
                        a[q * n + r] = nrq;
                    }
                    let vrp = v[r * n + p];
                    let vrq = v[r * n + q];
                    v[r * n + p] = c * vrp - s * vrq;
                    v[r * n + q] = s * vrp + c * vrq;
                }
            }
        }
    }

    let evals: Vec<f64> = (0..n).map(|i| a[i * n + i]).collect();
    (evals, v)
}

/// Project a symmetric `n x n` matrix onto `{ Q >= floor * I }` (PSD cone when `floor = 0.0`).
fn project_psd(q: &[f64], n: usize, floor: f64) -> (Vec<f64>, f64) {
    let (evals, v) = jacobi_symmetric_eigen(q, n);
    let min_ev = evals.iter().copied().fold(f64::INFINITY, f64::min);
    let mut out = vec![0.0; n * n];
    for r in 0..n {
        let lam = evals[r].max(floor);
        if lam == 0.0 {
            continue;
        }
        for i in 0..n {
            let vir = v[i * n + r] * lam;
            for j in i..n {
                out[i * n + j] += vir * v[j * n + r];
            }
        }
    }
    for i in 0..n {
        for j in (i + 1)..n {
            out[j * n + i] = out[i * n + j];
        }
    }
    (out, min_ev)
}

/// Exact rational pivoted `LDL^T` decomposition of a symmetric `n x n` matrix `Q` over `BigRational`.
/// Returns `Ok(Vec<(d_r, row_r)>)` with EVERY `d_r > 0` such that `Q = sum_r d_r * row_r * row_r^T`,
/// or `Err` if `Q` is not positive semidefinite.
fn exact_pivoted_ldlt(
    q_in: &[Vec<BigRational>],
) -> Result<Vec<(BigRational, Vec<BigRational>)>, String> {
    let n = q_in.len();
    let mut a = q_in.to_vec();
    let mut perm: Vec<usize> = (0..n).collect();
    let mut factors: Vec<(BigRational, Vec<BigRational>)> = Vec::new();

    for r in 0..n {
        // Choose pivot p >= r maximizing diagonal A[p][p]
        let mut best_p = r;
        for p in (r + 1)..n {
            if a[p][p] > a[best_p][best_p] {
                best_p = p;
            }
        }
        if a[best_p][best_p].is_negative() {
            return Err("Negative diagonal pivot in exact LDL^T (not PSD)".to_string());
        }
        if a[best_p][best_p].is_zero() {
            // Remaining submatrix MUST be identically zero for PSD
            for row in a.iter().take(n).skip(r) {
                for cell in row.iter().take(n).skip(r) {
                    if !cell.is_zero() {
                        return Err(
                            "Zero diagonal with nonzero off-diagonal in exact LDL^T (indefinite)"
                                .to_string(),
                        );
                    }
                }
            }
            break;
        }

        if best_p != r {
            a.swap(r, best_p);
            for row in &mut a {
                row.swap(r, best_p);
            }
            perm.swap(r, best_p);
        }

        let d_r = a[r][r].clone();
        let mut l_perm = vec![BigRational::zero(); n];
        l_perm[r] = BigRational::one();
        for j in (r + 1)..n {
            l_perm[j] = &a[r][j] / &d_r;
        }

        // Schur complement update
        for i in (r + 1)..n {
            let factor = &d_r * &l_perm[i];
            for j in i..n {
                let delta = &factor * &l_perm[j];
                a[i][j] -= &delta;
                if i != j {
                    a[j][i] = a[i][j].clone();
                }
            }
        }

        // Unpermute vector back to original monomial basis order
        let mut v_orig = vec![BigRational::zero(); n];
        for idx in r..n {
            v_orig[perm[idx]] = l_perm[idx].clone();
        }
        factors.push((d_r, v_orig));
    }

    Ok(factors)
}

/// Convert exact rational `LDL^T` factors + monomial basis into exact integer `CertSosDecomp`
/// and positive integer scale `S > 0` such that `S * target = expand_sos(s0)`.
fn factors_to_int_sos(
    basis: &[CertMono],
    factors: &[(BigRational, Vec<BigRational>)],
) -> (BigInt, Vec<(BigInt, PolyInt)>) {
    // 1. Scale each polynomial vector `v_r` to integer coefficients `q_r`, adjusting weight `d_r / M_r^2`
    let mut rat_terms: Vec<(BigRational, PolyInt)> = Vec::new();
    for (d_r, v_r) in factors {
        let mut m_lcm = BigInt::one();
        for c in v_r {
            if !c.is_zero() {
                m_lcm = m_lcm.lcm(c.denom());
            }
        }
        let mut q_int: PolyInt = Vec::new();
        let mut coeff_gcd = BigInt::zero();
        for (idx, c) in v_r.iter().enumerate() {
            if !c.is_zero() {
                let ci = c.numer() * (&m_lcm / c.denom());
                coeff_gcd = if coeff_gcd.is_zero() {
                    ci.abs()
                } else {
                    coeff_gcd.gcd(&ci.abs())
                };
                q_int.push((basis[idx].clone(), ci));
            }
        }
        if q_int.is_empty() {
            continue;
        }
        if coeff_gcd > BigInt::one() {
            for (_, ci) in &mut q_int {
                *ci /= &coeff_gcd;
            }
            let eff_scale_q = BigRational::new(m_lcm.clone(), coeff_gcd);
            let eff_w = d_r / (&eff_scale_q * &eff_scale_q);
            rat_terms.push((eff_w, q_int));
        } else {
            let eff_w = d_r / BigRational::from_integer(&m_lcm * &m_lcm);
            rat_terms.push((eff_w, q_int));
        }
    }

    // 2. Clear denominators across all weights `eff_w` into global scale `S > 0`
    let mut s_lcm = BigInt::one();
    for (w, _) in &rat_terms {
        s_lcm = s_lcm.lcm(w.denom());
    }
    let mut int_terms: Vec<(BigInt, PolyInt)> = rat_terms
        .into_iter()
        .map(|(w, q)| (w.numer() * (&s_lcm / w.denom()), q))
        .collect();

    // 3. Divide `S` and all integer weights by their global GCD for cleanest certificates
    let mut g = s_lcm.clone();
    for (w, _) in &int_terms {
        g = g.gcd(w);
    }
    if g > BigInt::one() {
        s_lcm /= &g;
        for (w, _) in &mut int_terms {
            *w /= &g;
        }
    }

    (s_lcm, int_terms)
}

/// Automatically synthesize an exact Sum-of-Squares certificate proving `target(x) >= 0` globally
/// over `ℝ^n`, cross-verified by `.orgnc` (`< 1 ms`) and emitted to zero-sorry Lean 4.
pub fn synthesize_global_sos(
    model_id: &str,
    target_in: &PolyInt,
    tcb_hash: &str,
    max_iters: usize,
) -> Result<SosSynthesisResult, String> {
    let target_map = normalize_poly_int(target_in);
    if target_map.is_empty() {
        let bundle = OrganonBundle::seal(
            model_id.to_string(),
            tcb_hash.to_string(),
            CertificatePayload::PositivstellensatzSOS {
                target: vec![],
                s0: vec![],
                ineq_terms: vec![],
                eq_terms: vec![],
            },
        );
        verify_bundle_independent(&bundle)?;
        let lean_source = emit_sos_module(model_id, &[], &[], &[], &[]);
        return Ok(SosSynthesisResult {
            model_id: model_id.to_string(),
            positive_scale: "1".to_string(),
            gram_dim: 0,
            sos_terms_count: 0,
            dykstra_iters: 0,
            bundle,
            lean_source,
        });
    }

    let basis = build_monomial_basis(&target_map)?;
    let k = basis.len();
    if k == 0 {
        return Err("Empty monomial basis after Newton-polytope pruning".to_string());
    }

    // Exact Gatermann-Parrilo sign-symmetry reduction:
    // If every monomial in `target` has EVEN degree in variable `v` (i.e. p(..., -x_v, ...) = p(..., x_v, ...)),
    // then for any PSD Gram matrix Q representing p, the group-averaged Q' = (Q + D_v Q D_v)/2 is STILL PSD,
    // represents p identically, and has Q'_{ij} = 0 whenever (deg_v(m_i) + deg_v(m_j)) is odd.
    let mut max_var_idx = 0usize;
    for m in &basis {
        for &(v, _) in m {
            max_var_idx = max_var_idx.max(v + 1);
        }
    }
    let mut even_sym_vars = vec![true; max_var_idx];
    for m in target_map.keys() {
        for &(v, e) in m {
            if v < max_var_idx && (e & 1) != 0 {
                even_sym_vars[v] = false;
            }
        }
    }
    let is_sym_allowed = |prod: &CertMono| -> bool {
        prod.iter()
            .all(|&(v, e)| v >= max_var_idx || !even_sym_vars[v] || (e & 1) == 0)
    };

    // Group all symmetry-allowed (i, j) pairs by sum monomial `m_i + m_j`
    let mut groups: BTreeMap<CertMono, Vec<(usize, usize)>> = BTreeMap::new();
    let mut forbidden_entries: Vec<(usize, usize)> = Vec::new();
    for i in 0..k {
        for j in 0..k {
            let prod = mul_mono(&basis[i], &basis[j]);
            if is_sym_allowed(&prod) {
                groups.entry(prod).or_default().push((i, j));
            } else {
                forbidden_entries.push((i, j));
            }
        }
    }

    // Ensure every target monomial is representable by the basis
    for m in target_map.keys() {
        if !groups.contains_key(m) {
            return Err(format!(
                "Target monomial {:?} is outside SOS Gram span (polynomial cannot be SOS)",
                m
            ));
        }
    }

    // Floating target coefficients
    let mut target_f64: BTreeMap<CertMono, f64> = BTreeMap::new();
    let mut scale_norm = 1.0f64;
    for (m, c) in &target_map {
        let cf = c.to_f64().ok_or("Coefficient too large for f64")?;
        scale_norm = scale_norm.max(cf.abs());
        target_f64.insert(m.clone(), cf);
    }

    // Try multiple interiority floors (strictly positive interior first for robust rational rounding,
    // then boundary floor 0.0 for rank-deficient boundary SOS polynomials like `(x^2 - y^2)^2`)
    let floors = [1e-4 * scale_norm, 1e-6 * scale_norm, 0.0];
    let mut best_q: Option<Vec<f64>> = None;
    let mut used_iters = 0usize;

    for &psd_floor in &floors {
        let mut q = vec![0.0f64; k * k];
        let mut p_aff = vec![0.0f64; k * k];
        let mut p_psd = vec![0.0f64; k * k];

        // Warm-start on affine subspace
        for (m, pairs) in &groups {
            let c_val = target_f64.get(m).copied().unwrap_or(0.0);
            let avg = c_val / (pairs.len() as f64);
            for &(i, j) in pairs {
                q[i * k + j] = avg;
            }
        }

        let mut converged = false;
        for iter in 1..=max_iters {
            used_iters = iter;
            // Dykstra step 1: project `q + p_psd` onto PSD cone
            let mut y = vec![0.0f64; k * k];
            for idx in 0..(k * k) {
                y[idx] = q[idx] + p_psd[idx];
            }
            let (q_psd, _) = project_psd(&y, k, psd_floor);
            for idx in 0..(k * k) {
                p_psd[idx] = y[idx] - q_psd[idx];
            }

            // Dykstra step 2: project `q_psd + p_aff` onto affine coefficient subspace
            let mut z = vec![0.0f64; k * k];
            for idx in 0..(k * k) {
                z[idx] = q_psd[idx] + p_aff[idx];
            }
            let mut q_aff = z.clone();
            let mut max_aff_err = 0.0f64;
            for (m, pairs) in &groups {
                let c_val = target_f64.get(m).copied().unwrap_or(0.0);
                let sum: f64 = pairs.iter().map(|&(i, j)| z[i * k + j]).sum();
                let diff = c_val - sum;
                max_aff_err = max_aff_err.max(diff.abs());
                let adj = diff / (pairs.len() as f64);
                for &(i, j) in pairs {
                    q_aff[i * k + j] += adj;
                }
            }
            for &(i, j) in &forbidden_entries {
                q_aff[i * k + j] = 0.0;
            }
            for idx in 0..(k * k) {
                p_aff[idx] = z[idx] - q_aff[idx];
            }
            q = q_aff;

            if iter % 10 == 0 || iter == max_iters {
                let (_, min_ev) = project_psd(&q, k, 0.0);
                // For interior floors, stop as soon as strictly interior; for boundary floor 0.0,
                // require tight convergence so rank-deficient Gram matrices round cleanly.
                let ev_tol = if psd_floor > 0.0 {
                    psd_floor * 0.5
                } else {
                    -1e-10 * scale_norm
                };
                let aff_tol = if psd_floor > 0.0 {
                    1e-4 * scale_norm
                } else {
                    1e-8 * scale_norm
                };
                if min_ev >= ev_tol && max_aff_err <= aff_tol {
                    converged = true;
                    break;
                }
            }
        }
        let (_, final_min_ev) = project_psd(&q, k, 0.0);
        // Always attempt exact rational rounding when close to PSD (even on tangent
        // rank-deficient boundaries where Dykstra converges sublinearly): exact_pivoted_ldlt
        // and verify_bundle_independent guarantee zero false positives.
        if converged || final_min_ev >= -0.25 * scale_norm {
            if let Ok(res) = round_and_certify_gram(
                model_id,
                &target_map,
                &basis,
                &groups,
                &q,
                tcb_hash,
                used_iters,
            ) {
                return Ok(res);
            }
            best_q = Some(q);
        }
    }

    if let Some(q) = best_q {
        if let Ok(res) = round_and_certify_gram(
            model_id,
            &target_map,
            &basis,
            &groups,
            &q,
            tcb_hash,
            used_iters,
        ) {
            return Ok(res);
        }
    }

    if let Some(wit) = find_negative_witness(target_in) {
        return Err(format!(
            "NOT_SOS_REFUTED: polynomial attains negative value {} at x = {:?}",
            wit.value, wit.point
        ));
    }

    Err("SOS synthesis did not find a PSD Gram matrix within iteration budget".to_string())
}

fn round_and_certify_gram(
    model_id: &str,
    target_map: &BTreeMap<CertMono, BigInt>,
    basis: &[CertMono],
    groups: &BTreeMap<CertMono, Vec<(usize, usize)>>,
    q_f64: &[f64],
    tcb_hash: &str,
    dykstra_iters: usize,
) -> Result<SosSynthesisResult, String> {
    let k = basis.len();
    let denoms: &[i64] = &[1, 2, 4, 6, 12, 60, 1000, 10_000, 1_000_000];

    for &den in denoms {
        let den_bi = BigInt::from(den);
        let mut q_rat = vec![vec![BigRational::zero(); k]; k];
        let mut non_finite = false;
        for i in 0..k {
            for j in i..k {
                let scaled = (q_f64[i * k + j] * (den as f64)).round();
                let Some(rounded_bi) = BigInt::from_f64(scaled) else {
                    non_finite = true;
                    break;
                };
                let r = BigRational::new(rounded_bi, den_bi.clone());
                q_rat[i][j] = r.clone();
                q_rat[j][i] = r;
            }
            if non_finite {
                break;
            }
        }
        if non_finite {
            continue;
        }
        // Exact affine residual repair in BigRational so `z^T Q_rat z == target(x)` IDENTICALLY
        for (m, pairs) in groups {
            let target_c = target_map
                .get(m)
                .map(|c| BigRational::from_integer(c.clone()))
                .unwrap_or_else(BigRational::zero);
            let mut sum = BigRational::zero();
            for &(i, j) in pairs {
                sum += &q_rat[i][j];
            }
            let diff = target_c - sum;
            if !diff.is_zero() {
                let adj = diff / BigRational::from_integer(BigInt::from(pairs.len()));
                for &(i, j) in pairs {
                    q_rat[i][j] += &adj;
                }
            }
        }

        if let Ok(factors) = exact_pivoted_ldlt(&q_rat) {
            let (scale_s, int_terms) = factors_to_int_sos(basis, &factors);
            let scaled_target: PolyInt = target_map
                .iter()
                .map(|(m, c)| (m.clone(), c * &scale_s))
                .collect();

            let cert_target: CertPolyInt = scaled_target
                .iter()
                .map(|(m, c)| (m.clone(), c.to_string()))
                .collect();
            let cert_s0: CertSosDecomp = int_terms
                .iter()
                .map(|(w, q)| {
                    (
                        w.to_string(),
                        q.iter().map(|(m, c)| (m.clone(), c.to_string())).collect(),
                    )
                })
                .collect();

            let bundle = OrganonBundle::seal(
                model_id.to_string(),
                tcb_hash.to_string(),
                CertificatePayload::PositivstellensatzSOS {
                    target: cert_target,
                    s0: cert_s0,
                    ineq_terms: vec![],
                    eq_terms: vec![],
                },
            );
            // Independent < 1 ms exact arithmetic verification!
            verify_bundle_independent(&bundle)?;

            let lean_source = emit_sos_module(model_id, &scaled_target, &int_terms, &[], &[]);
            return Ok(SosSynthesisResult {
                model_id: model_id.to_string(),
                positive_scale: scale_s.to_string(),
                gram_dim: k,
                sos_terms_count: int_terms.len(),
                dykstra_iters,
                bundle,
                lean_source,
            });
        }
    }

    Err("Exact rational LDL^T failed on all rounding grids".to_string())
}

/// Synthesize a Positivstellensatz / S-procedure certificate proving `target(x) >= 0`
/// on the semialgebraic set `{ x : g_i(x) >= 0 }`, using constant positive multipliers `lam_i >= 0`
/// (exact S-procedure: `target(x) - sum_i lam_i * g_i(x)` is SOS -> `target = s0 + sum_i lam_i * g_i`).
/// Covers trapping regions (Lorenz-63), Control Barrier Functions, and positive-orthant Lyapunov stability.
pub fn synthesize_s_procedure_sos(
    model_id: &str,
    target_in: &PolyInt,
    constraints_with_weights: &[(PolyInt, BigInt)],
    tcb_hash: &str,
    max_iters: usize,
) -> Result<SosSynthesisResult, String> {
    let mut residual = normalize_poly_int(target_in);
    for (g, lam) in constraints_with_weights {
        if lam.is_negative() {
            return Err("S-procedure multiplier must be >= 0".to_string());
        }
        let g_norm = normalize_poly_int(g);
        for (m, c) in g_norm {
            *residual.entry(m).or_insert_with(BigInt::zero) -= lam * c;
        }
    }
    residual.retain(|_, v| !v.is_zero());
    let res_poly: PolyInt = residual.into_iter().collect();
    let inner = synthesize_global_sos(model_id, &res_poly, tcb_hash, max_iters)?;
    let scale_s: BigInt = inner
        .positive_scale
        .parse()
        .map_err(|_| "Invalid scale integer".to_string())?;

    let target_map = normalize_poly_int(target_in);
    let scaled_target: PolyInt = target_map
        .iter()
        .map(|(m, c)| (m.clone(), c * &scale_s))
        .collect();
    let cert_target: CertPolyInt = scaled_target
        .iter()
        .map(|(m, c)| (m.clone(), c.to_string()))
        .collect();

    let CertificatePayload::PositivstellensatzSOS { s0, .. } = &inner.bundle.payload else {
        return Err("Expected PositivstellensatzSOS payload".to_string());
    };

    let mut ineq_terms_cert = Vec::new();
    let mut ineq_terms_lean = Vec::new();
    for (g, lam) in constraints_with_weights {
        let g_norm: PolyInt = normalize_poly_int(g).into_iter().collect();
        let w = lam * &scale_s;
        if w.is_zero() {
            continue;
        }
        let s_i_cert: CertSosDecomp = vec![(w.to_string(), vec![(vec![], "1".to_string())])];
        let g_cert: CertPolyInt = g_norm
            .iter()
            .map(|(m, c)| (m.clone(), c.to_string()))
            .collect();
        ineq_terms_cert.push((s_i_cert, g_cert));
        ineq_terms_lean.push((vec![(w, vec![(vec![], BigInt::one())])], g_norm));
    }

    let s0_lean: Vec<(BigInt, PolyInt)> = s0
        .iter()
        .map(|(w_s, q_s)| {
            let w: BigInt = w_s.parse().unwrap_or_default();
            let q: PolyInt = q_s
                .iter()
                .map(|(m, c)| (m.clone(), c.parse().unwrap_or_default()))
                .collect();
            (w, q)
        })
        .collect();

    let bundle = OrganonBundle::seal(
        model_id.to_string(),
        tcb_hash.to_string(),
        CertificatePayload::PositivstellensatzSOS {
            target: cert_target,
            s0: s0.clone(),
            ineq_terms: ineq_terms_cert,
            eq_terms: vec![],
        },
    );
    verify_bundle_independent(&bundle)?;
    let lean_source = emit_sos_module(model_id, &scaled_target, &s0_lean, &ineq_terms_lean, &[]);

    Ok(SosSynthesisResult {
        model_id: model_id.to_string(),
        positive_scale: scale_s.to_string(),
        gram_dim: inner.gram_dim,
        sos_terms_count: inner.sos_terms_count,
        dykstra_iters: inner.dykstra_iters,
        bundle,
        lean_source,
    })
}

/// Automatic S-procedure / Putinar scalar multiplier synthesizer:
/// Given `target(x)` and a single semialgebraic constraint `g(x) >= 0` (e.g., Region-of-Attraction
/// level set `rho - V(x) >= 0` or Control Barrier Function safe set `h(x) >= 0`), automatically
/// searches exact positive rational multipliers `lambda = p/q > 0` such that
/// `q * target(x) - p * g(x)` is globally SOS, emitting a verified `.orgnc` + Lean 4 certificate!
pub fn synthesize_auto_s_procedure_sos(
    model_id: &str,
    target_in: &PolyInt,
    constraint_g: &PolyInt,
    tcb_hash: &str,
    max_iters: usize,
) -> Result<SosSynthesisResult, String> {
    // 1. First try global SOS (lambda = 0)
    if let Ok(res) = synthesize_global_sos(model_id, target_in, tcb_hash, max_iters) {
        return Ok(res);
    }
    // 2. Search compact rational multipliers `p / q` (clean small integers first for fast Lean `decide`)
    let candidates: &[(i64, i64)] = &[
        (1, 1),
        (1, 2),
        (2, 1),
        (1, 4),
        (3, 2),
        (3, 1),
        (4, 1),
        (1, 8),
        (5, 2),
        (6, 1),
        (8, 1),
        (12, 1),
        (16, 1),
        (1, 16),
    ];
    for &(p, q) in candidates {
        let q_bi = BigInt::from(q);
        let p_bi = BigInt::from(p);
        let scaled_target: PolyInt = target_in
            .iter()
            .map(|(m, c)| (m.clone(), c * &q_bi))
            .collect();
        if let Ok(mut res) = synthesize_s_procedure_sos(
            model_id,
            &scaled_target,
            &[(constraint_g.clone(), p_bi)],
            tcb_hash,
            max_iters,
        ) {
            if let Ok(inner_scale) = res.positive_scale.parse::<BigInt>() {
                res.positive_scale = (inner_scale * &q_bi).to_string();
            }
            return Ok(res);
        }
    }
    Err("Automatic S-procedure search found no valid rational multiplier lambda >= 0".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn automatic_sos_certifies_4d_higgs_2hdm_and_refutes_unbounded_lambda() {
        // 4D quartic 2HDM-like potential:
        // V(x0, x1, x2, x3) = 2(x0^2 + x1^2)^2 + 3(x2^2 + x3^2)^2 - 4(x0^2+x1^2)(x2^2+x3^2) + (x0*x3 - x1*x2)^2
        // Expand directly to integer polynomial:
        let x0_2 = vec![(vec![(0, 2)], BigRational::one())];
        let x1_2 = vec![(vec![(1, 2)], BigRational::one())];
        let x2_2 = vec![(vec![(2, 2)], BigRational::one())];
        let x3_2 = vec![(vec![(3, 2)], BigRational::one())];
        let r1 = add_scaled_poly_rat(&x0_2, &BigRational::one(), &x1_2);
        let r2 = add_scaled_poly_rat(&x2_2, &BigRational::one(), &x3_2);
        let cross = vec![
            (vec![(0, 1), (3, 1)], BigRational::one()),
            (vec![(1, 1), (2, 1)], -BigRational::one()),
        ];
        let t1 = mul_poly_rat(&r1, &r1);
        let t2 = mul_poly_rat(&r2, &r2);
        let t12 = mul_poly_rat(&r1, &r2);
        let tc = mul_poly_rat(&cross, &cross);
        let v = add_scaled_poly_rat(
            &add_scaled_poly_rat(
                &add_scaled_poly_rat(
                    &add_scaled_poly_rat(&[], &BigRational::from_integer(2.into()), &t1),
                    &BigRational::from_integer(3.into()),
                    &t2,
                ),
                &BigRational::from_integer((-4).into()),
                &t12,
            ),
            &BigRational::one(),
            &tc,
        );
        let (v_int, _) = poly_rat_to_int(&v);

        let cert = synthesize_global_sos("higgs_2hdm_4d", &v_int, "tcb_test", 1500).unwrap();
        assert!(verify_bundle_independent(&cert.bundle).is_ok());
        assert!(cert.sos_terms_count >= 1);
        assert!(cert.lean_source.contains("isPositivstellensatzCert"));

        // Negative test: flip lambda_1 < 0 => MUST fail & return explicit negative refutation witness!
        let mut unbounded = v_int;
        for (m, c) in &mut unbounded {
            if m == &vec![(0, 4)] {
                *c = BigInt::from(-1);
            }
        }
        let err =
            synthesize_global_sos("higgs_unbounded", &unbounded, "tcb_test", 500).unwrap_err();
        assert!(
            err.contains("NOT_SOS_REFUTED"),
            "Expected refutation witness on lambda1 < 0, got: {}",
            err
        );
    }

    #[test]
    fn automatic_sos_certifies_lorenz63_trapping_ellipsoid_and_cbf() {
        // Lorenz-63: dx = 10(y - x), dy = 28x - y - xz, dz = xy - (8/3)z
        // Classic Lyapunov function V(x,y,z) = x^2 + y^2 + (z - 38)^2
        // V̇ = 2x(10y - 10x) + 2y(28x - y - xz) + 2(z - 38)(xy - (8/3)z)
        //    = -20 x^2 - 2 y^2 - (16/3) z^2 + (608/3) z
        // Outside ellipsoid, -V̇ + C >= 0 globally! Compute -V̇ + 1850 >= 0 automatically:
        let r = |n: i64, d: i64| BigRational::new(BigInt::from(n), BigInt::from(d));
        let rhs: Vec<PolyRat> = vec![
            vec![(vec![(1, 1)], r(10, 1)), (vec![(0, 1)], r(-10, 1))],
            vec![
                (vec![(0, 1)], r(28, 1)),
                (vec![(1, 1)], r(-1, 1)),
                (vec![(0, 1), (2, 1)], r(-1, 1)),
            ],
            vec![(vec![(0, 1), (1, 1)], r(1, 1)), (vec![(2, 1)], r(-8, 3))],
        ];
        // V = x^2 + y^2 + (z - 38)^2 = x^2 + y^2 + z^2 - 76z + 1444
        let v_poly: PolyRat = vec![
            (vec![(0, 2)], r(1, 1)),
            (vec![(1, 2)], r(1, 1)),
            (vec![(2, 2)], r(1, 1)),
            (vec![(2, 1)], r(-76, 1)),
            (vec![], r(1444, 1)),
        ];
        // Global dissipativity: C - V̇ >= 0 for C = 2000 (> 1925.333...) proves all trajectories enter a bounded trapping ball
        let neg_vdot = neg_lyapunov_derivative_rat(&rhs, &v_poly);
        let target_rat = add_scaled_poly_rat(&neg_vdot, &r(2000, 1), &[(vec![], r(1, 1))]);
        let (target_int, _) = poly_rat_to_int(&target_rat);
        let cert =
            synthesize_global_sos("lorenz63_trapping", &target_int, "tcb_test", 1000).unwrap();
        assert!(verify_bundle_independent(&cert.bundle).is_ok());

        // Control Barrier Function (CBF) for damped Duffing safe ball h(x,y) = 4 - x^2 - y^2:
        // System: dx = y, dy = -y - x - x^3; alpha = 2 => ḣ + 2 h = 2 y^2 + 2 x^3 y + 8 - 2x^2 - 2y^2 ...
        // Better: linear-damped safe ball for dx = -x, dy = -y, h = 1 - x^2 - y^2, alpha = 2 => ḣ + 2h = 2 >= 0!
        let lin_rhs: Vec<PolyRat> = vec![
            vec![(vec![(0, 1)], r(-1, 1))],
            vec![(vec![(1, 1)], r(-1, 1))],
        ];
        let h_cbf: PolyRat = vec![
            (vec![], r(1, 1)),
            (vec![(0, 2)], r(-1, 1)),
            (vec![(1, 2)], r(-1, 1)),
        ];
        let cbf_p = cbf_safety_poly_rat(&lin_rhs, &h_cbf, &r(2, 1));
        let (cbf_int, _) = poly_rat_to_int(&cbf_p);
        let cbf_cert = synthesize_global_sos("cbf_safe_ball", &cbf_int, "tcb_test", 500).unwrap();
        assert!(verify_bundle_independent(&cbf_cert.bundle).is_ok());
    }

    #[test]
    fn automatic_sos_handles_rank_deficient_boundary_and_s_procedure() {
        // Rank-deficient boundary polynomial: (x^2 - y^2)^2 = x^4 - 2 x^2 y^2 + y^4 (min = 0 along x = ±y)
        let boundary_poly: PolyInt = vec![
            (vec![(0, 4)], BigInt::from(1)),
            (vec![(0, 2), (1, 2)], BigInt::from(-2)),
            (vec![(1, 4)], BigInt::from(1)),
        ];
        let b_cert =
            synthesize_global_sos("boundary_quartic", &boundary_poly, "tcb_test", 1000).unwrap();
        assert!(verify_bundle_independent(&b_cert.bundle).is_ok());

        // S-procedure: prove `x^2 + y^2 - 1 >= 0` on `{ x^2 + y^2 - 4 >= 0 }` with multiplier 1
        let target: PolyInt = vec![
            (vec![(0, 2)], BigInt::from(1)),
            (vec![(1, 2)], BigInt::from(1)),
            (vec![], BigInt::from(-1)),
        ];
        let g: PolyInt = vec![
            (vec![(0, 2)], BigInt::from(1)),
            (vec![(1, 2)], BigInt::from(1)),
            (vec![], BigInt::from(-4)),
        ];
        let sp = synthesize_s_procedure_sos(
            "s_proc_annulus",
            &target,
            &[(g, BigInt::from(1))],
            "tcb_test",
            500,
        )
        .unwrap();
        assert!(verify_bundle_independent(&sp.bundle).is_ok());
        assert!(sp.lean_source.contains("ineqTerms"));
    }

    #[test]
    fn sos_certifies_even_parity_counterexample_x6_minus_3x2_plus_2() {
        // p(x) = x^6 - 3x^2 + 2 = (x^3 - x)^2 + 2(x^2 - 1)^2 has no x^4 term,
        // yet requires x^2 in its Gram basis (tests sound facial reduction).
        let p: PolyInt = vec![
            (vec![(0, 6)], BigInt::from(1)),
            (vec![(0, 2)], BigInt::from(-3)),
            (vec![], BigInt::from(2)),
        ];
        let cert = synthesize_global_sos("even_x6_counterexample", &p, "tcb_test", 1500)
            .expect("x^6 - 3x^2 + 2 IS globally SOS and must be certified");
        assert!(verify_bundle_independent(&cert.bundle).is_ok());
    }

    #[test]
    fn exact_pivoted_ldlt_rejects_indefinite_matrix_directly() {
        let indefinite = vec![
            vec![BigRational::from_integer(1.into()), BigRational::zero()],
            vec![BigRational::zero(), BigRational::from_integer((-1).into())],
        ];
        assert!(
            exact_pivoted_ldlt(&indefinite).is_err(),
            "exact_pivoted_ldlt MUST reject negative diagonal pivots directly"
        );
    }

    #[test]
    fn auto_s_procedure_certifies_obstacle_cbf_without_manual_multiplier() {
        // Prove `2(x^2 + y^2 - 1) + (x^2 + y^2) >= 0` on `g(x,y) = x^2 + y^2 - 1 >= 0`
        // i.e. target = 3 x^2 + 3 y^2 - 2 (negative at origin, >= 0 on g >= 0 via lambda = 2)
        let target: PolyInt = vec![
            (vec![(0, 2)], BigInt::from(3)),
            (vec![(1, 2)], BigInt::from(3)),
            (vec![], BigInt::from(-2)),
        ];
        let g: PolyInt = vec![
            (vec![(0, 2)], BigInt::from(1)),
            (vec![(1, 2)], BigInt::from(1)),
            (vec![], BigInt::from(-1)),
        ];
        let cert =
            synthesize_auto_s_procedure_sos("auto_obstacle_cbf", &target, &g, "tcb_test", 600)
                .expect("auto S-procedure must discover valid multiplier");
        assert!(verify_bundle_independent(&cert.bundle).is_ok());
        assert!(cert.lean_source.contains("ineqTerms"));
    }
}
