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

impl Add for Interval {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self {
            lo: (self.lo + rhs.lo).next_down(),
            hi: (self.hi + rhs.hi).next_up(),
        }
    }
}

impl Sub for Interval {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self {
            lo: (self.lo - rhs.hi).next_down(),
            hi: (self.hi - rhs.lo).next_up(),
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
        let min = products.iter().copied().fold(f64::INFINITY, f64::min);
        let max = products.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        Self {
            lo: min.next_down(),
            hi: max.next_up(),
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
        Self { lo: x.clone(), hi: x }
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

    pub fn pow(&self, exp: u32) -> Self {
        let mut acc = Self::point(BigRational::one());
        for _ in 0..exp {
            acc = acc.mul(self);
        }
        acc
    }

    pub fn step_hull(&self, h: &BigRational) -> Self {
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
}

/// Multivariate rational polynomial term `(monomial, coeff)` matching `OrganonKernel.Dynamics.PolyQ`.
pub type MonoQ = Vec<(usize, u32)>;
pub type PolyQ = Vec<(MonoQ, BigRational)>;

/// Exact interval evaluation of a multivariate polynomial `p` on box `B`.
pub fn eval_poly_interval_exact(box_iv: &[RationalInterval], poly: &PolyQ) -> RationalInterval {
    let mut acc = RationalInterval::point(BigRational::zero());
    for (mono, coeff) in poly {
        let mut term = RationalInterval::point(coeff.clone());
        for &(var, exp) in mono {
            let v_iv = box_iv
                .get(var)
                .cloned()
                .unwrap_or_else(|| RationalInterval::point(BigRational::zero()));
            term = term.mul(&v_iv.pow(exp));
        }
        acc = acc.add(&term);
    }
    acc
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
            let f_boxes: Vec<RationalInterval> = rhs
                .iter()
                .map(|fi| eval_poly_interval_exact(&apriori, fi))
                .collect();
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
        let y_end: Vec<RationalInterval> = (0..d)
            .map(|i| {
                let f_box = eval_poly_interval_exact(&apriori, &rhs[i]);
                current[i]
                    .add(&h_iv.mul(&f_box))
                    .round_outward(grid_den)
            })
            .collect();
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
}
