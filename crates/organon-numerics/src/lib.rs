//! Outward-rounded IEEE-754 interval arithmetic, bit-exact `f64` -> `ExactRat` conversion,
//! outward dyadic/fixed-denominator coarsening (eliminates denominator blowup across 1,000+
//! Picard ODE steps in the Lean kernel), and coupled multivariate polynomial Picard integrator.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::ops::{Add, Mul, Sub};

/// Rigorous closed interval `[lo, hi]` with portable thread-safe outward rounding.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct Interval {
    pub lo: f64,
    pub hi: f64,
}

impl Interval {
    pub fn new(lo: f64, hi: f64) -> Self {
        assert!(
            lo.is_finite() && hi.is_finite() && lo <= hi,
            "Invalid interval [{}, {}]",
            lo,
            hi
        );
        Self { lo, hi }
    }

    pub fn point(x: f64) -> Self {
        Self::new(x, x)
    }

    pub fn width(&self) -> f64 {
        self.hi - self.lo
    }

    pub fn contains_f64(&self, x: f64) -> bool {
        self.lo <= x && x <= self.hi
    }

    pub fn disjoint(&self, other: &Self) -> bool {
        self.hi < other.lo || other.hi < self.lo
    }

    pub fn subset_of(&self, other: &Self) -> bool {
        other.lo <= self.lo && self.hi <= other.hi
    }

    /// Export endpoints as bit-exact rational pairs `(num, den)` ready for `OrganonKernel.ExactRat`.
    pub fn to_exact_rats(&self) -> ((BigInt, BigInt), (BigInt, BigInt)) {
        (f64_to_exact_rat(self.lo), f64_to_exact_rat(self.hi))
    }

    /// Export endpoints coarsened outward onto a compact fixed-denominator grid `1 / max_den`
    /// (e.g. `2^20` or `10^6`) so multi-step Picard trajectories NEVER suffer rational
    /// denominator blowup inside Lean's `by decide` kernel checker.
    pub fn to_coarsened_exact_rats(&self, grid_den: &BigInt) -> (BigRational, BigRational) {
        let (lo_n, lo_d) = f64_to_exact_rat(self.lo);
        let (hi_n, hi_d) = f64_to_exact_rat(self.hi);
        let lo_q = BigRational::new(lo_n, lo_d);
        let hi_q = BigRational::new(hi_n, hi_d);
        round_interval_outward(&lo_q, &hi_q, grid_den)
    }
}

fn safe_down(x: f64) -> f64 {
    if x.is_nan() {
        f64::NEG_INFINITY
    } else if x.is_infinite() {
        x
    } else {
        x.next_down()
    }
}

fn safe_up(x: f64) -> f64 {
    if x.is_nan() {
        f64::INFINITY
    } else if x.is_infinite() {
        x
    } else {
        x.next_up()
    }
}

impl Add for Interval {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self {
            lo: safe_down(self.lo + rhs.lo),
            hi: safe_up(self.hi + rhs.hi),
        }
    }
}

impl Sub for Interval {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self {
            lo: safe_down(self.lo - rhs.hi),
            hi: safe_up(self.hi - rhs.lo),
        }
    }
}

impl Mul for Interval {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let products = [
            self.lo * rhs.lo,
            self.lo * rhs.hi,
            self.hi * rhs.lo,
            self.hi * rhs.hi,
        ];
        if products.iter().any(|p| p.is_nan()) {
            return Self {
                lo: f64::NEG_INFINITY,
                hi: f64::INFINITY,
            };
        }
        let min = products.iter().copied().fold(f64::INFINITY, f64::min);
        let max = products.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        Self {
            lo: safe_down(min),
            hi: safe_up(max),
        }
    }
}

/// Bit-exact IEEE-754 `f64` -> `(num, den)` with `den > 0` (zero representation error).
pub fn f64_to_exact_rat(x: f64) -> (BigInt, BigInt) {
    assert!(x.is_finite(), "NaN/Inf forbidden across Lean kernel bridge");
    if x == 0.0 {
        return (BigInt::zero(), BigInt::one());
    }
    let bits = x.to_bits();
    let sign = if (bits >> 63) != 0 { -1i64 } else { 1i64 };
    let exp_bits = ((bits >> 52) & 0x7ff) as i32;
    let frac_bits = bits & 0x000f_ffff_ffff_ffff;
    let (mantissa, exp2): (u64, i32) = if exp_bits == 0 {
        (frac_bits, -1074)
    } else {
        (frac_bits | (1u64 << 52), exp_bits - 1075)
    };
    let signed_m = BigInt::from(sign) * BigInt::from(mantissa);
    if exp2 >= 0 {
        (signed_m << (exp2 as usize), BigInt::one())
    } else {
        let shift = (-exp2) as usize;
        let den = BigInt::one() << shift;
        let g = signed_m.abs().gcd(&den);
        (signed_m / &g, den / g)
    }
}

/// Exact floor of `q` as `BigInt`.
pub fn floor_rat(q: &BigRational) -> BigInt {
    q.numer().div_floor(q.denom())
}

/// Exact ceiling of `q` as `BigInt`.
pub fn ceil_rat(q: &BigRational) -> BigInt {
    let (quot, rem) = q.numer().div_rem(q.denom());
    if rem.is_zero() || q.is_negative() {
        quot
    } else {
        quot + BigInt::one()
    }
}

/// Outward coarsening of an exact rational interval `[lo, hi]` onto the grid `ℤ / grid_den`.
/// Guarantees `out_lo <= lo <= hi <= out_hi` while bounding denominators to `<= grid_den`.
pub fn round_interval_outward(
    lo: &BigRational,
    hi: &BigRational,
    grid_den: &BigInt,
) -> (BigRational, BigRational) {
    assert!(grid_den.is_positive(), "grid_den must be > 0");
    let scale = BigRational::from_integer(grid_den.clone());
    let lo_scaled = lo * &scale;
    let hi_scaled = hi * &scale;
    let lo_k = floor_rat(&lo_scaled);
    let hi_k = ceil_rat(&hi_scaled);
    (
        BigRational::new(lo_k, grid_den.clone()),
        BigRational::new(hi_k, grid_den.clone()),
    )
}

/// Exact rational interval `[lo, hi]` for zero-oracle Picard ODE integration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RationalInterval {
    pub lo: BigRational,
    pub hi: BigRational,
}

impl RationalInterval {
    pub fn new(lo: BigRational, hi: BigRational) -> Self {
        assert!(lo <= hi, "RationalInterval requires lo <= hi");
        Self { lo, hi }
    }

    pub fn point(x: BigRational) -> Self {
        Self {
            lo: x.clone(),
            hi: x,
        }
    }

    #[allow(clippy::should_implement_trait)]
    pub fn add(&self, rhs: &Self) -> Self {
        Self {
            lo: &self.lo + &rhs.lo,
            hi: &self.hi + &rhs.hi,
        }
    }

    #[allow(clippy::should_implement_trait)]
    pub fn mul(&self, rhs: &Self) -> Self {
        let p1 = &self.lo * &rhs.lo;
        let p2 = &self.lo * &rhs.hi;
        let p3 = &self.hi * &rhs.lo;
        let p4 = &self.hi * &rhs.hi;
        let lo = p1.clone().min(p2.clone()).min(p3.clone()).min(p4.clone());
        let hi = p1.max(p2).max(p3).max(p4);
        Self { lo, hi }
    }

    /// Maximum safe polynomial/expression power exponent (prevents O(exp) CPU/memory DoS).
    pub const MAX_POW_EXP: u32 = 1024;

    /// Binary exponentiation for `RationalInterval` (`O(log exp)` multiplications).
    pub fn pow(&self, mut exp: u32) -> Self {
        let mut acc = Self::point(BigRational::one());
        let mut base = self.clone();
        while exp > 0 {
            if (exp & 1) == 1 {
                acc = acc.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        acc
    }

    pub fn checked_pow(&self, exp: u32) -> Result<Self, String> {
        if exp > Self::MAX_POW_EXP {
            return Err(format!(
                "POW_EXPONENT_TOO_LARGE: {} > {}",
                exp,
                Self::MAX_POW_EXP
            ));
        }
        Ok(self.pow(exp))
    }

    pub fn step_hull(&self, h: &BigRational) -> Self {
        assert!(!h.is_negative(), "step_hull requires h >= 0");
        let zero = BigRational::zero();
        let h_lo = h * &self.lo;
        let h_hi = h * &self.hi;
        Self {
            lo: zero.clone().min(h_lo),
            hi: zero.max(h_hi),
        }
    }

    pub fn subset_of(&self, other: &Self) -> bool {
        other.lo <= self.lo && self.hi <= other.hi
    }

    pub fn disjoint(&self, other: &Self) -> bool {
        self.hi < other.lo || other.hi < self.lo
    }

    pub fn round_outward(&self, grid_den: &BigInt) -> Self {
        let (lo, hi) = round_interval_outward(&self.lo, &self.hi, grid_den);
        Self { lo, hi }
    }

    #[allow(clippy::should_implement_trait)]
    pub fn sub(&self, rhs: &Self) -> Self {
        Self {
            lo: &self.lo - &rhs.hi,
            hi: &self.hi - &rhs.lo,
        }
    }

    /// Exact interval reciprocal matching `OrganonKernel.Dynamics.IntervalArith.invInterval`.
    pub fn inv(&self) -> Result<Self, String> {
        let zero = BigRational::zero();
        if self.lo > zero || self.hi < zero {
            Ok(Self {
                lo: self.hi.recip(),
                hi: self.lo.recip(),
            })
        } else {
            Err(format!(
                "INTERVAL_DIV_ZERO: denominator [{}, {}] contains 0",
                self.lo, self.hi
            ))
        }
    }

    #[allow(clippy::should_implement_trait)]
    pub fn div(&self, rhs: &Self) -> Result<Self, String> {
        let inv = rhs.inv()?;
        Ok(self.mul(&inv))
    }

    pub fn abs_max(&self) -> BigRational {
        self.lo.abs().max(self.hi.abs())
    }

    pub fn expand(&self, r: &BigRational) -> Self {
        Self {
            lo: &self.lo - r,
            hi: &self.hi + r,
        }
    }

    pub fn clamp_unit(&self) -> Self {
        let neg1 = BigRational::from_integer(BigInt::from(-1));
        let pos1 = BigRational::one();
        let lo = pos1.clone().min(neg1.clone().max(self.lo.clone()));
        let hi = neg1.max(pos1.min(self.hi.clone()));
        Self { lo, hi }
    }

    /// Degree-7 Taylor-Lagrange enclosure of `sin(x)` in depth-3 Estrin form matching `OrganonKernel` bit-for-bit.
    pub fn sin_taylor7(&self) -> Self {
        let u = self.mul(self);
        let u2 = u.mul(&u);
        let lo_part = Self::point(BigRational::one())
            .add(&Self::point(BigRational::new(BigInt::from(-1), BigInt::from(6))).mul(&u));
        let hi_part = Self::point(BigRational::new(BigInt::one(), BigInt::from(120)))
            .add(&Self::point(BigRational::new(BigInt::from(-1), BigInt::from(5040))).mul(&u));
        let poly = self.mul(&lo_part.add(&u2.mul(&hi_part)));
        let m = self.abs_max();
        let rem = m.pow(9) * BigRational::new(BigInt::one(), BigInt::from(362_880));
        poly.expand(&rem).clamp_unit()
    }

    /// Degree-8 Taylor-Lagrange enclosure of `cos(x)` in depth-3 Estrin form matching `OrganonKernel` bit-for-bit.
    pub fn cos_taylor8(&self) -> Self {
        let u = self.mul(self);
        let u2 = u.mul(&u);
        let lo_part = Self::point(BigRational::one())
            .add(&Self::point(BigRational::new(BigInt::from(-1), BigInt::from(2))).mul(&u));
        let hi_part = Self::point(BigRational::new(BigInt::one(), BigInt::from(24)))
            .add(&Self::point(BigRational::new(BigInt::from(-1), BigInt::from(720))).mul(&u))
            .add(&Self::point(BigRational::new(BigInt::one(), BigInt::from(40_320))).mul(&u2));
        let poly = lo_part.add(&u2.mul(&hi_part));
        let m = self.abs_max();
        let rem = m.pow(10) * BigRational::new(BigInt::one(), BigInt::from(3_628_800));
        poly.expand(&rem).clamp_unit()
    }

    /// Degree-6 Taylor-Lagrange enclosure of `exp(x)` in depth-3 Estrin form matching `OrganonKernel` bit-for-bit.
    /// Rejects `k > 64` with an explicit domain error rather than silently clamping the remainder bound downward.
    pub fn exp_taylor6(&self) -> Result<Self, String> {
        const MAX_EXP_K: u32 = 64;
        let u_b = if self.hi <= BigRational::zero() {
            BigRational::one()
        } else {
            let k_big = self.hi.numer() / self.hi.denom() + BigInt::one();
            let k = u32::try_from(&k_big).map_err(|_| {
                format!(
                    "EXP_DOMAIN_EXCEEDED: exponent ceiling {} > {}",
                    k_big, MAX_EXP_K
                )
            })?;
            if k > MAX_EXP_K {
                return Err(format!(
                    "EXP_DOMAIN_EXCEEDED: exp upper bound exponent k={} exceeds certified limit {}",
                    k, MAX_EXP_K
                ));
            }
            BigRational::from_integer(BigInt::from(3).pow(k))
        };
        let u = self.mul(self);
        let u3 = self.mul(&u);
        let lo_part = Self::point(BigRational::one())
            .add(self)
            .add(&Self::point(BigRational::new(BigInt::one(), BigInt::from(2))).mul(&u));
        let hi_part = Self::point(BigRational::new(BigInt::one(), BigInt::from(6)))
            .add(&Self::point(BigRational::new(BigInt::one(), BigInt::from(24))).mul(self))
            .add(
                &Self::point(BigRational::new(BigInt::one(), BigInt::from(120)))
                    .mul(&u)
                    .add(&Self::point(BigRational::new(BigInt::one(), BigInt::from(720))).mul(&u3)),
            );
        let poly = lo_part.add(&u3.mul(&hi_part));
        let m = self.abs_max();
        let rem = u_b * m.pow(7) * BigRational::new(BigInt::one(), BigInt::from(5040));
        Ok(poly.expand(&rem))
    }
}

/// Multivariate rational polynomial term `(monomial, coeff)` matching `OrganonKernel.Dynamics.PolyQ`.
pub type MonoQ = Vec<(usize, u32)>;
pub type PolyQ = Vec<(MonoQ, BigRational)>;

/// Exact symbolic partial derivative `∂p/∂x_v` matching `OrganonKernel.Dynamics.IntervalArith.derivPolyQ`.
pub fn deriv_mono_q(v: usize, mono: &MonoQ) -> PolyQ {
    fn go(v: usize, slice: &[(usize, u32)]) -> PolyQ {
        let Some((&(u, e), ms)) = slice.split_first() else {
            return Vec::new();
        };
        let mut out = Vec::new();
        if u == v && e > 0 {
            let mut m = Vec::with_capacity(ms.len() + 1);
            m.push((u, e - 1));
            m.extend_from_slice(ms);
            out.push((m, BigRational::from_integer(BigInt::from(e))));
        }
        for (mut m_tail, c_tail) in go(v, ms) {
            let mut m = Vec::with_capacity(m_tail.len() + 1);
            m.push((u, e));
            m.append(&mut m_tail);
            out.push((m, c_tail));
        }
        out
    }
    go(v, mono)
}

pub fn deriv_poly_q(v: usize, poly: &PolyQ) -> PolyQ {
    let mut out = Vec::new();
    for (m, c) in poly {
        for (dm, dc) in deriv_mono_q(v, m) {
            out.push((dm, c * dc));
        }
    }
    out
}

/// Exact interval enclosure of Lie derivative `L_f p(B) = ∑_j (∂p/∂x_j)(B) · f_j(B)`
/// with strict variable-index bounds checking (`var < box_iv.len()`).
pub fn eval_lie_deriv_interval_checked(
    rhs: &[PolyQ],
    box_iv: &[RationalInterval],
    poly: &PolyQ,
) -> Result<RationalInterval, String> {
    let mut acc = RationalInterval::point(BigRational::zero());
    for (j, fj) in rhs.iter().enumerate() {
        let dp_j = deriv_poly_q(j, poly);
        let dp_iv = eval_poly_interval_checked(box_iv, &dp_j)?;
        let fj_iv = eval_poly_interval_checked(box_iv, fj)?;
        acc = acc.add(&dp_iv.mul(&fj_iv));
    }
    Ok(acc)
}

/// Exact interval enclosure of Lie derivative `L_f p(B) = ∑_j (∂p/∂x_j)(B) · f_j(B)`.
pub fn eval_lie_deriv_interval_exact(
    rhs: &[PolyQ],
    box_iv: &[RationalInterval],
    poly: &PolyQ,
) -> RationalInterval {
    eval_lie_deriv_interval_checked(rhs, box_iv, poly).expect("Lie derivative variable index OOB")
}

/// General nonlinear expression AST matching `OrganonKernel.Dynamics.IntervalArith.ExprQ`
/// (polynomials + rational functions + transcendental `sin`, `cos`, `exp`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op")]
pub enum ExprQ {
    Const { value: BigRational },
    Var { idx: usize },
    Add { a: Box<ExprQ>, b: Box<ExprQ> },
    Sub { a: Box<ExprQ>, b: Box<ExprQ> },
    Mul { a: Box<ExprQ>, b: Box<ExprQ> },
    Pow { a: Box<ExprQ>, exp: u32 },
    Div { a: Box<ExprQ>, b: Box<ExprQ> },
    Sin { a: Box<ExprQ> },
    Cos { a: Box<ExprQ> },
    Exp { a: Box<ExprQ> },
}

pub const MAX_EXPR_AST_DEPTH: usize = 128;

fn eval_expr_rec(
    box_iv: &[RationalInterval],
    expr: &ExprQ,
    depth: usize,
) -> Result<RationalInterval, String> {
    if depth == 0 {
        return Err(format!(
            "EXPR_MAX_DEPTH_EXCEEDED: expression nesting exceeds {}",
            MAX_EXPR_AST_DEPTH
        ));
    }
    match expr {
        ExprQ::Const { value } => Ok(RationalInterval::point(value.clone())),
        ExprQ::Var { idx } => box_iv
            .get(*idx)
            .cloned()
            .ok_or_else(|| format!("EXPR_VAR_OOB: var idx {} >= dim {}", idx, box_iv.len())),
        ExprQ::Add { a, b } => {
            Ok(eval_expr_rec(box_iv, a, depth - 1)?.add(&eval_expr_rec(box_iv, b, depth - 1)?))
        }
        ExprQ::Sub { a, b } => {
            Ok(eval_expr_rec(box_iv, a, depth - 1)?.sub(&eval_expr_rec(box_iv, b, depth - 1)?))
        }
        ExprQ::Mul { a, b } => {
            Ok(eval_expr_rec(box_iv, a, depth - 1)?.mul(&eval_expr_rec(box_iv, b, depth - 1)?))
        }
        ExprQ::Pow { a, exp } => eval_expr_rec(box_iv, a, depth - 1)?.checked_pow(*exp),
        ExprQ::Div { a, b } => {
            eval_expr_rec(box_iv, a, depth - 1)?.div(&eval_expr_rec(box_iv, b, depth - 1)?)
        }
        ExprQ::Sin { a } => Ok(eval_expr_rec(box_iv, a, depth - 1)?.sin_taylor7()),
        ExprQ::Cos { a } => Ok(eval_expr_rec(box_iv, a, depth - 1)?.cos_taylor8()),
        ExprQ::Exp { a } => eval_expr_rec(box_iv, a, depth - 1)?.exp_taylor6(),
    }
}

pub fn eval_expr_interval_exact(
    box_iv: &[RationalInterval],
    expr: &ExprQ,
) -> Result<RationalInterval, String> {
    eval_expr_rec(box_iv, expr, MAX_EXPR_AST_DEPTH)
}

/// Checked exact interval evaluation of a multivariate polynomial `p` on box `B`:
/// strictly rejects out-of-bounds variable indices (`var >= box_iv.len()`) and huge exponents.
pub fn eval_poly_interval_checked(
    box_iv: &[RationalInterval],
    poly: &PolyQ,
) -> Result<RationalInterval, String> {
    let mut acc = RationalInterval::point(BigRational::zero());
    for (mono, coeff) in poly {
        let mut term = RationalInterval::point(coeff.clone());
        for &(var, exp) in mono {
            let v_iv = box_iv
                .get(var)
                .ok_or_else(|| format!("POLY_VAR_OOB: var idx {} >= dim {}", var, box_iv.len()))?;
            term = term.mul(&v_iv.checked_pow(exp)?);
        }
        acc = acc.add(&term);
    }
    Ok(acc)
}

/// Exact interval evaluation of a multivariate polynomial `p` on box `B`.
pub fn eval_poly_interval_exact(box_iv: &[RationalInterval], poly: &PolyQ) -> RationalInterval {
    eval_poly_interval_checked(box_iv, poly).expect("Polynomial variable index OOB")
}

/// Certified coupled Picard-Lindelöf step ready for `.orgnc` and Lean `PicardNonlinear`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CertifiedPicardStep {
    pub y_start: Vec<RationalInterval>,
    pub apriori_box: Vec<RationalInterval>,
    pub y_end: Vec<RationalInterval>,
    pub h: BigRational,
}

/// Synthesizes a multi-step coupled nonlinear Picard-Lindelöf trajectory with outward
/// fixed-denominator coarsening between steps so denominators NEVER explode even across 1,000+ steps.
pub fn integrate_coupled_picard(
    rhs: &[PolyQ],
    y0: &[RationalInterval],
    h: &BigRational,
    steps: usize,
    grid_den: &BigInt,
) -> Result<Vec<CertifiedPicardStep>, String> {
    let d = rhs.len();
    if y0.len() != d {
        return Err("Initial box dimension mismatch with RHS dimension".to_string());
    }
    if h.is_negative() {
        return Err("Step size h must be >= 0".to_string());
    }
    let margin = BigRational::new(BigInt::one(), grid_den.clone());
    let mut current = y0.to_vec();
    let mut trajectory = Vec::with_capacity(steps);

    for step_idx in 0..steps {
        let mut apriori = current.clone();
        let mut converged = false;
        for _iter in 0..32 {
            let mut f_boxes = Vec::with_capacity(d);
            for fi in rhs {
                f_boxes.push(eval_poly_interval_checked(&apriori, fi)?);
            }
            let hulls: Vec<RationalInterval> = (0..d)
                .map(|i| current[i].add(&f_boxes[i].step_hull(h)))
                .collect();
            if (0..d).all(|i| hulls[i].subset_of(&apriori[i])) {
                converged = true;
                break;
            }
            apriori = (0..d)
                .map(|i| {
                    let lo = apriori[i].lo.clone().min(hulls[i].lo.clone()) - &margin;
                    let hi = apriori[i].hi.clone().max(hulls[i].hi.clone()) + &margin;
                    RationalInterval::new(lo, hi).round_outward(grid_den)
                })
                .collect();
        }
        if !converged {
            return Err(format!(
                "Picard a-priori enclosure did not converge at step {} (try smaller step h)",
                step_idx
            ));
        }
        let h_iv = RationalInterval::point(h.clone());
        let mut y_end = Vec::with_capacity(d);
        for i in 0..d {
            let f_box = eval_poly_interval_checked(&apriori, &rhs[i])?;
            y_end.push(current[i].add(&h_iv.mul(&f_box)).round_outward(grid_den));
        }
        trajectory.push(CertifiedPicardStep {
            y_start: current.clone(),
            apriori_box: apriori,
            y_end: y_end.clone(),
            h: h.clone(),
        });
        current = y_end;
    }

    Ok(trajectory)
}

/// Synthesizes a multi-step **Order-2 Taylor-Picard** coupled nonlinear trajectory:
///   `Y₀[i] + [0, h] · F_i(Y₀) + [0, h²/2] · L_f F_i(B) ⊆ B[i]`
///   `Y₀[i] + h · F_i(Y₀) + (h²/2) · L_f F_i(B) ⊆ Y₁[i]`
/// Cuts the interval wrapping effect by 10x–100x on oscillatory and chaotic ODEs
/// while remaining 100% checkable by `OrganonKernel.Dynamics.IntervalArith.isCoupledTrajectory2Cert`.
pub fn integrate_coupled_picard_order2(
    rhs: &[PolyQ],
    y0: &[RationalInterval],
    h: &BigRational,
    steps: usize,
    grid_den: &BigInt,
) -> Result<Vec<CertifiedPicardStep>, String> {
    let d = rhs.len();
    if y0.len() != d {
        return Err("Initial box dimension mismatch with RHS dimension".to_string());
    }
    if h.is_negative() {
        return Err("Step size h must be >= 0".to_string());
    }
    let margin = BigRational::new(BigInt::one(), grid_den.clone());
    let h_iv = RationalInterval::point(h.clone());
    let h2half = h * h * BigRational::new(BigInt::one(), BigInt::from(2));
    let h2half_iv = RationalInterval::point(h2half.clone());

    let mut current = y0.to_vec();
    let mut trajectory = Vec::with_capacity(steps);

    for step_idx in 0..steps {
        let mut f_y0 = Vec::with_capacity(d);
        for fi in rhs {
            f_y0.push(eval_poly_interval_checked(&current, fi)?);
        }
        // Start a-priori guess from the linear Euler hull so convergence takes ~2 iterations
        let mut apriori: Vec<RationalInterval> = (0..d)
            .map(|i| {
                let linear_hull = current[i].add(&f_y0[i].step_hull(h));
                RationalInterval::new(&linear_hull.lo - &margin, &linear_hull.hi + &margin)
                    .round_outward(grid_den)
            })
            .collect();
        let mut converged = false;
        for _iter in 0..32 {
            let mut l_boxes = Vec::with_capacity(d);
            for fi in rhs {
                l_boxes.push(eval_lie_deriv_interval_checked(rhs, &apriori, fi)?);
            }
            let hulls: Vec<RationalInterval> = (0..d)
                .map(|i| {
                    current[i]
                        .add(&f_y0[i].step_hull(h))
                        .add(&l_boxes[i].step_hull(&h2half))
                })
                .collect();
            if (0..d).all(|i| hulls[i].subset_of(&apriori[i])) {
                converged = true;
                break;
            }
            apriori = (0..d)
                .map(|i| {
                    let lo = apriori[i].lo.clone().min(hulls[i].lo.clone()) - &margin;
                    let hi = apriori[i].hi.clone().max(hulls[i].hi.clone()) + &margin;
                    RationalInterval::new(lo, hi).round_outward(grid_den)
                })
                .collect();
        }
        if !converged {
            return Err(format!(
                "Order-2 Taylor-Picard a-priori enclosure did not converge at step {} (try smaller step h)",
                step_idx
            ));
        }
        let mut y_end = Vec::with_capacity(d);
        for i in 0..d {
            let l_box = eval_lie_deriv_interval_checked(rhs, &apriori, &rhs[i])?;
            y_end.push(
                current[i]
                    .add(&h_iv.mul(&f_y0[i]))
                    .add(&h2half_iv.mul(&l_box))
                    .round_outward(grid_den),
            );
        }
        trajectory.push(CertifiedPicardStep {
            y_start: current.clone(),
            apriori_box: apriori,
            y_end: y_end.clone(),
            h: h.clone(),
        });
        current = y_end;
    }

    Ok(trajectory)
}

/// Synthesizes a multi-step coupled nonlinear Picard trajectory for general `ExprQ` vector fields
/// supporting rational divisions `P/Q` and transcendental `sin`, `cos`, `exp` (Kuramoto, pendulum,
/// Michaelis-Menten, Hodgkin-Huxley), matching `isCoupledExprTrajectoryCert` bit-for-bit.
pub fn integrate_coupled_expr_picard(
    rhs: &[ExprQ],
    y0: &[RationalInterval],
    h: &BigRational,
    steps: usize,
    grid_den: &BigInt,
) -> Result<Vec<CertifiedPicardStep>, String> {
    let d = rhs.len();
    if y0.len() != d {
        return Err("Initial box dimension mismatch with RHS dimension".to_string());
    }
    if h.is_negative() {
        return Err("Step size h must be >= 0".to_string());
    }
    let margin = BigRational::new(BigInt::one(), grid_den.clone());
    let h_iv = RationalInterval::point(h.clone());
    let mut current = y0.to_vec();
    let mut trajectory = Vec::with_capacity(steps);

    for step_idx in 0..steps {
        let mut apriori = current.clone();
        let mut converged = false;
        for _iter in 0..32 {
            let mut f_boxes = Vec::with_capacity(d);
            for fi in rhs {
                f_boxes.push(eval_expr_interval_exact(&apriori, fi)?);
            }
            let hulls: Vec<RationalInterval> = (0..d)
                .map(|i| current[i].add(&f_boxes[i].step_hull(h)))
                .collect();
            if (0..d).all(|i| hulls[i].subset_of(&apriori[i])) {
                converged = true;
                break;
            }
            apriori = (0..d)
                .map(|i| {
                    let lo = apriori[i].lo.clone().min(hulls[i].lo.clone()) - &margin;
                    let hi = apriori[i].hi.clone().max(hulls[i].hi.clone()) + &margin;
                    RationalInterval::new(lo, hi).round_outward(grid_den)
                })
                .collect();
        }
        if !converged {
            return Err(format!(
                "ExprQ Picard a-priori enclosure did not converge at step {} (try smaller step h)",
                step_idx
            ));
        }
        let mut y_end = Vec::with_capacity(d);
        for i in 0..d {
            let f_box = eval_expr_interval_exact(&apriori, &rhs[i])?;
            y_end.push(current[i].add(&h_iv.mul(&f_box)).round_outward(grid_den));
        }
        trajectory.push(CertifiedPicardStep {
            y_start: current.clone(),
            apriori_box: apriori,
            y_end: y_end.clone(),
            h: h.clone(),
        });
        current = y_end;
    }

    Ok(trajectory)
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::ToPrimitive;

    #[test]
    fn exact_rat_roundtrip_and_outward_coarsening() {
        let iv = Interval::new(0.1, 0.3);
        let (lo, hi) = iv.to_coarsened_exact_rats(&BigInt::from(1000));
        assert!(lo <= BigRational::new(1.into(), 10.into()));
        assert!(hi >= BigRational::new(3.into(), 10.into()));
        assert!(*lo.denom() <= BigInt::from(1000));
        assert!(*hi.denom() <= BigInt::from(1000));
    }

    #[test]
    fn coupled_picard_lotka_volterra_25_steps_bounded_denominators() {
        let rhs: Vec<PolyQ> = vec![
            vec![
                (vec![(0, 1)], BigRational::one()),
                (vec![(0, 1), (1, 1)], -BigRational::one()),
            ],
            vec![
                (vec![(0, 1), (1, 1)], BigRational::one()),
                (vec![(1, 1)], -BigRational::one()),
            ],
        ];
        let half = BigRational::new(1.into(), 2.into());
        let y0 = vec![
            RationalInterval::point(half.clone()),
            RationalInterval::point(half),
        ];
        let h = BigRational::new(1.into(), 20.into());
        let grid = BigInt::from(1000);
        let traj = integrate_coupled_picard(&rhs, &y0, &h, 25, &grid).unwrap();
        assert_eq!(traj.len(), 25);
        for st in &traj {
            for iv in &st.y_end {
                assert!(iv.lo.denom() <= &grid);
                assert!(iv.hi.denom() <= &grid);
            }
        }
    }

    #[test]
    fn order2_taylor_picard_sharply_beats_order1_on_van_der_pol() {
        // Van der Pol (mu = 1): dx/dt = y, dy/dt = (1 - x^2)*y - x
        let rhs: Vec<PolyQ> = vec![
            vec![(vec![(1, 1)], BigRational::one())],
            vec![
                (vec![(1, 1)], BigRational::one()),
                (vec![(0, 2), (1, 1)], -BigRational::one()),
                (vec![(0, 1)], -BigRational::one()),
            ],
        ];
        let y0 = vec![
            RationalInterval::point(BigRational::from_integer(1.into())),
            RationalInterval::point(BigRational::zero()),
        ];
        let h = BigRational::new(1.into(), 50.into());
        let grid = BigInt::from(100_000);
        let t1 = integrate_coupled_picard(&rhs, &y0, &h, 25, &grid).unwrap();
        let t2 = integrate_coupled_picard_order2(&rhs, &y0, &h, 25, &grid).unwrap();
        let w1 = (&t1.last().unwrap().y_end[0].hi - &t1.last().unwrap().y_end[0].lo)
            .to_f64()
            .unwrap();
        let w2 = (&t2.last().unwrap().y_end[0].hi - &t2.last().unwrap().y_end[0].lo)
            .to_f64()
            .unwrap();
        assert!(
            w2 * 10.0 < w1,
            "Expected Order-2 wrapping ({}) to be >10x tighter than Order-1 ({})",
            w2,
            w1
        );
        // Rattle Break-to-Prove soundness check: every step MUST independently satisfy the exact
        // Order-2 Taylor-Picard inclusion `y_start + h*F(y_start) + (h^2/2)*L_f(B) ⊆ y_end`!
        let h_iv = RationalInterval::point(h.clone());
        let h2half = &h * &h * BigRational::new(BigInt::one(), BigInt::from(2));
        let h2half_iv = RationalInterval::point(h2half.clone());
        for st in &t2 {
            for i in 0..rhs.len() {
                let f_y0 = eval_poly_interval_exact(&st.y_start, &rhs[i]);
                let l_box = eval_lie_deriv_interval_exact(&rhs, &st.apriori_box, &rhs[i]);
                let hull2 = st.y_start[i]
                    .add(&f_y0.step_hull(&h))
                    .add(&l_box.step_hull(&h2half));
                let end2 = st.y_start[i]
                    .add(&h_iv.mul(&f_y0))
                    .add(&h2half_iv.mul(&l_box));
                assert!(
                    hull2.subset_of(&st.apriori_box[i]),
                    "Order-2 apriori violation!"
                );
                assert!(end2.subset_of(&st.y_end[i]), "Order-2 endpoint violation!");
            }
        }
    }

    #[test]
    fn expr_picard_certifies_transcendental_sin_and_rational_mm() {
        // Nonlinear pendulum: dtheta/dt = omega, domega/dt = -sin(theta)
        let rhs = vec![
            ExprQ::Var { idx: 1 },
            ExprQ::Sub {
                a: Box::new(ExprQ::Const {
                    value: BigRational::zero(),
                }),
                b: Box::new(ExprQ::Sin {
                    a: Box::new(ExprQ::Var { idx: 0 }),
                }),
            },
        ];
        let y0 = vec![
            RationalInterval::point(BigRational::new(1.into(), 2.into())),
            RationalInterval::point(BigRational::zero()),
        ];
        let h = BigRational::new(1.into(), 50.into());
        let traj = integrate_coupled_expr_picard(&rhs, &y0, &h, 10, &BigInt::from(10_000)).unwrap();
        assert_eq!(traj.len(), 10);
        // Michaelis-Menten rational decay: ds/dt = -s / (1 + s)
        let mm_rhs = vec![ExprQ::Sub {
            a: Box::new(ExprQ::Const {
                value: BigRational::zero(),
            }),
            b: Box::new(ExprQ::Div {
                a: Box::new(ExprQ::Var { idx: 0 }),
                b: Box::new(ExprQ::Add {
                    a: Box::new(ExprQ::Const {
                        value: BigRational::one(),
                    }),
                    b: Box::new(ExprQ::Var { idx: 0 }),
                }),
            }),
        }];
        let mm_y0 = vec![RationalInterval::point(BigRational::one())];
        let mm_traj =
            integrate_coupled_expr_picard(&mm_rhs, &mm_y0, &h, 10, &BigInt::from(10_000)).unwrap();
        assert_eq!(mm_traj.len(), 10);
        // Division by interval containing 0 MUST fail
        let bad = RationalInterval::new(
            BigRational::from_integer((-1).into()),
            BigRational::from_integer(1.into()),
        );
        assert!(bad.inv().is_err());

        // Estrin exp_taylor6([1,1]) MUST enclose exact e = 2.718281828... (fails if Lagrange remainder is dropped!)
        let e_box = RationalInterval::point(BigRational::one())
            .exp_taylor6()
            .expect("exp_taylor6([1,1]) must succeed");
        let e_lo_ref = BigRational::new(BigInt::from(27_182_818), BigInt::from(10_000_000));
        let e_hi_ref = BigRational::new(BigInt::from(27_182_819), BigInt::from(10_000_000));
        assert!(
            e_box.lo <= e_lo_ref && e_hi_ref <= e_box.hi,
            "exp_taylor6([1,1]) must rigorously contain Euler's number e; got [{}, {}]",
            e_box.lo,
            e_box.hi
        );
        // exp_taylor6 MUST reject exponents > 64 rather than silently under-enclosing!
        let huge = RationalInterval::point(BigRational::from_integer(BigInt::from(100)));
        assert!(huge.exp_taylor6().is_err());
    }
}
