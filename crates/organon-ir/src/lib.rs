//! Exact-rational Scientific Model IR, MathML AST, SI Unit Dimensions,
//! exact decimal parser (zero f64 drift), and anti-false-positive structural classifier.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use thiserror::Error;

#[derive(Debug, Error)]
pub enum DecimalParseError {
    #[error("Invalid exact decimal literal: '{0}'")]
    Invalid(String),
}

/// Maximum absolute base-10 exponent permitted by `parse_decimal_exact` (prevents OOM DoS
/// from adversarial literals like `"1e2000000000"`).
pub const MAX_EXACT_DECIMAL_EXP10: i64 = 10_000;

fn parse_decimal_single(raw: &str) -> Result<BigRational, DecimalParseError> {
    let s = raw.trim();
    if s.is_empty() || s.contains('/') {
        return Err(DecimalParseError::Invalid(raw.to_string()));
    }
    let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = s.strip_prefix('+') {
        (false, r)
    } else {
        (false, s)
    };
    let (mantissa_str, exp10): (&str, i64) = match rest.find(['e', 'E']) {
        Some(pos) => {
            let exp_val = rest[pos + 1..]
                .trim()
                .parse::<i64>()
                .map_err(|_| DecimalParseError::Invalid(raw.to_string()))?;
            (&rest[..pos], exp_val)
        }
        None => (rest, 0),
    };
    let (int_part, frac_part) = match mantissa_str.find('.') {
        Some(pos) => (&mantissa_str[..pos], &mantissa_str[pos + 1..]),
        None => (mantissa_str, ""),
    };
    if (int_part.is_empty() && frac_part.is_empty())
        || !int_part.chars().all(|c| c.is_ascii_digit())
        || !frac_part.chars().all(|c| c.is_ascii_digit())
    {
        return Err(DecimalParseError::Invalid(raw.to_string()));
    }
    let digits = format!("{}{}", int_part, frac_part);
    let mut num = BigInt::parse_bytes(digits.as_bytes(), 10)
        .ok_or_else(|| DecimalParseError::Invalid(raw.to_string()))?;
    if neg {
        num = -num;
    }
    if num.is_zero() {
        return Ok(BigRational::zero());
    }
    let frac_len =
        i64::try_from(frac_part.len()).map_err(|_| DecimalParseError::Invalid(raw.to_string()))?;
    let total_exp = exp10
        .checked_sub(frac_len)
        .ok_or_else(|| DecimalParseError::Invalid(raw.to_string()))?;
    if total_exp.unsigned_abs() > MAX_EXACT_DECIMAL_EXP10 as u64 {
        return Err(DecimalParseError::Invalid(format!(
            "Exponent {} exceeds safe exact limit ±{}",
            total_exp, MAX_EXACT_DECIMAL_EXP10
        )));
    }
    let ten = BigInt::from(10u32);
    if total_exp >= 0 {
        let scale = ten.pow(total_exp as u32);
        Ok(BigRational::from_integer(num * scale))
    } else {
        let den = ten.pow(total_exp.unsigned_abs() as u32);
        Ok(BigRational::new(num, den))
    }
}

/// Exact parsing from decimal/scientific/rational string (`"0.1"`, `"-2.5e-6"`, `"1/3"`)
/// directly into `BigRational` — ZERO intermediate `f64` conversion, ZERO IEEE-754 drift,
/// bounded against exponent OOM and nested `/` stack-overflow DoS.
pub fn parse_decimal_exact(raw: &str) -> Result<BigRational, DecimalParseError> {
    let s = raw.trim();
    if s.is_empty() {
        return Err(DecimalParseError::Invalid(raw.to_string()));
    }
    if let Some((num_s, den_s)) = s.split_once('/') {
        if den_s.contains('/') {
            return Err(DecimalParseError::Invalid(raw.to_string()));
        }
        let num = parse_decimal_single(num_s)?;
        let den = parse_decimal_single(den_s)?;
        if den.is_zero() {
            return Err(DecimalParseError::Invalid(raw.to_string()));
        }
        return Ok(num / den);
    }
    parse_decimal_single(s)
}

/// 7 SI base dimensions (L, M, T, I, Θ, N, J) plus decimal scale `10^scale_exp10`
/// (detects silent mM vs μM / nmol vs mmol bugs).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct UnitDim {
    pub l: i8,
    pub m: i8,
    pub t: i8,
    pub i: i8,
    pub theta: i8,
    pub n: i8,
    pub j: i8,
    pub scale_exp10: i16,
}

impl UnitDim {
    pub const DIMENSIONLESS: Self = Self {
        l: 0,
        m: 0,
        t: 0,
        i: 0,
        theta: 0,
        n: 0,
        j: 0,
        scale_exp10: 0,
    };

    pub fn to_si_array(&self) -> [i64; 7] {
        [
            self.l as i64,
            self.m as i64,
            self.t as i64,
            self.i as i64,
            self.theta as i64,
            self.n as i64,
            self.j as i64,
        ]
    }

    pub fn same_physical_dim(&self, other: &Self) -> bool {
        self.l == other.l
            && self.m == other.m
            && self.t == other.t
            && self.i == other.i
            && self.theta == other.theta
            && self.n == other.n
            && self.j == other.j
    }

    #[allow(clippy::should_implement_trait)]
    pub fn mul(self, rhs: Self) -> Self {
        Self {
            l: self.l.saturating_add(rhs.l),
            m: self.m.saturating_add(rhs.m),
            t: self.t.saturating_add(rhs.t),
            i: self.i.saturating_add(rhs.i),
            theta: self.theta.saturating_add(rhs.theta),
            n: self.n.saturating_add(rhs.n),
            j: self.j.saturating_add(rhs.j),
            scale_exp10: self.scale_exp10.saturating_add(rhs.scale_exp10),
        }
    }

    #[allow(clippy::should_implement_trait)]
    pub fn div(self, rhs: Self) -> Self {
        Self {
            l: self.l.saturating_sub(rhs.l),
            m: self.m.saturating_sub(rhs.m),
            t: self.t.saturating_sub(rhs.t),
            i: self.i.saturating_sub(rhs.i),
            theta: self.theta.saturating_sub(rhs.theta),
            n: self.n.saturating_sub(rhs.n),
            j: self.j.saturating_sub(rhs.j),
            scale_exp10: self.scale_exp10.saturating_sub(rhs.scale_exp10),
        }
    }

    pub fn pow_i8(self, k: i8) -> Self {
        Self {
            l: self.l.saturating_mul(k),
            m: self.m.saturating_mul(k),
            t: self.t.saturating_mul(k),
            i: self.i.saturating_mul(k),
            theta: self.theta.saturating_mul(k),
            n: self.n.saturating_mul(k),
            j: self.j.saturating_mul(k),
            scale_exp10: self.scale_exp10.saturating_mul(k as i16),
        }
    }

    pub fn is_dimensionless(&self) -> bool {
        self.same_physical_dim(&Self::DIMENSIONLESS)
    }

    /// Map an SBML unit `kind` string to base SI `UnitDim`.
    pub fn from_sbml_kind(kind: &str, scale: i16) -> Option<Self> {
        let mut d = match kind {
            "dimensionless" | "item" | "radian" | "steradian" => Self::DIMENSIONLESS,
            "metre" | "meter" => Self {
                l: 1,
                ..Default::default()
            },
            "litre" | "liter" => Self {
                l: 3,
                scale_exp10: -3, // 1 L = 10^-3 m^3
                ..Default::default()
            },
            "gram" => Self {
                m: 1,
                scale_exp10: -3, // 1 g = 10^-3 kg
                ..Default::default()
            },
            "kilogram" => Self {
                m: 1,
                ..Default::default()
            },
            "second" => Self {
                t: 1,
                ..Default::default()
            },
            "ampere" => Self {
                i: 1,
                ..Default::default()
            },
            "kelvin" => Self {
                theta: 1,
                ..Default::default()
            },
            "mole" => Self {
                n: 1,
                ..Default::default()
            },
            "candela" => Self {
                j: 1,
                ..Default::default()
            },
            "joule" => Self {
                m: 1,
                l: 2,
                t: -2,
                ..Default::default()
            },
            "newton" => Self {
                m: 1,
                l: 1,
                t: -2,
                ..Default::default()
            },
            "pascal" => Self {
                m: 1,
                l: -1,
                t: -2,
                ..Default::default()
            },
            "hertz" => Self {
                t: -1,
                ..Default::default()
            },
            "coulomb" => Self {
                i: 1,
                t: 1,
                ..Default::default()
            },
            "volt" => Self {
                m: 1,
                l: 2,
                t: -3,
                i: -1,
                ..Default::default()
            },
            _ => return None,
        };
        d.scale_exp10 = d.scale_exp10.saturating_add(scale);
        Some(d)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SpeciesRole {
    /// Evolves dynamically according to reactions (ODE state variable).
    Dynamic,
    /// `boundaryCondition="true"` or `constant="true"`: external reservoir / chemostat.
    BoundaryClamped,
}

/// Complete structural diagnosis performed BEFORE any audit to guarantee zero false positives.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ModelClass {
    /// Pure closed CRNT: integer stoichiometry, constant compartments, no rules/events/delays.
    PureCrnt,
    /// Open system with boundary/constant reservoirs; internal dynamic subnetwork analyzed cleanly.
    OpenSystemBoundary,
    /// At least one compartment has `constant="false"` (variable volume).
    VariableVolumeCompartment,
    /// Contains AssignmentRules, RateRules, or AlgebraicRules (DAE system).
    DaeWithRules,
    /// Contains discontinuous Events or delay differential equations (`csymbol delay`).
    HybridOrDelay,
    /// Fractional stoichiometry or symbolic `stoichiometryMath`.
    NonIntegerStoichiometry,
}

/// Content MathML 2.0 expression AST for `<kineticLaw>` and rules.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum MathExpr {
    Const(f64),
    Var(String),
    Add(Vec<MathExpr>),
    Sub(Box<MathExpr>, Box<MathExpr>),
    Neg(Box<MathExpr>),
    Mul(Vec<MathExpr>),
    Div(Box<MathExpr>, Box<MathExpr>),
    Pow(Box<MathExpr>, Box<MathExpr>),
    Exp(Box<MathExpr>),
    Ln(Box<MathExpr>),
    Unknown(String),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Compartment {
    pub id: String,
    pub size: BigRational,
    pub constant: bool,
    pub units: Option<String>,
}

impl Compartment {
    pub fn size_f64(&self) -> f64 {
        self.size.to_f64().unwrap_or(1.0)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Species {
    pub id: String,
    pub name: Option<String>,
    pub compartment: String,
    pub role: SpeciesRole,
    /// If `false` (default concentration units), molar balance carries `V_comp * [S]`.
    pub has_only_substance_units: bool,
    pub initial_value: Option<BigRational>,
    pub substance_units: Option<String>,
    #[serde(default)]
    pub sbo_term: Option<String>,
}

impl Species {
    /// True when this species is a CellDesigner/COPASI dummy source/sink placeholder
    /// (`SBO:0000291` = `EmptySet`, or named `null`/`EmptySet`) rather than a biological metabolite.
    pub fn is_empty_set_placeholder(&self) -> bool {
        if self.sbo_term.as_deref() == Some("SBO:0000291") {
            return true;
        }
        let id_lc = self.id.to_ascii_lowercase();
        if matches!(id_lc.as_str(), "null" | "emptyset" | "empty_set") {
            return true;
        }
        if let Some(ref nm) = self.name {
            let nm_lc = nm.to_ascii_lowercase();
            if matches!(nm_lc.as_str(), "null" | "emptyset" | "empty set") {
                return true;
            }
        }
        false
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StoichTerm {
    pub species_id: String,
    /// Exact rational stoichiometry parsed directly from XML string (zero `f64` drift).
    pub stoichiometry: BigRational,
}

impl StoichTerm {
    pub fn stoich_f64(&self) -> f64 {
        self.stoichiometry.to_f64().unwrap_or(1.0)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Reaction {
    pub id: String,
    pub reversible: bool,
    pub reactants: Vec<StoichTerm>,
    pub products: Vec<StoichTerm>,
    pub kinetic_law: Option<MathExpr>,
    pub local_parameters: BTreeMap<String, f64>,
    pub local_parameter_units: BTreeMap<String, String>,
}

impl Reaction {
    /// Returns true when the reaction is strictly INTERNAL to the dynamic species set:
    /// - non-empty reactants AND non-empty products (not an external source `∅ -> X` or sink `X -> ∅`),
    /// - every reactant and product is a `Dynamic` species (no clamped boundary reservoir driving it).
    ///
    /// Crucial for preventing false positives in 2nd-Law Farkas & Wegscheider audits on open living systems.
    pub fn is_closed_internal(&self, dyn_set: &std::collections::BTreeSet<&str>) -> bool {
        if self.reactants.is_empty() || self.products.is_empty() {
            return false;
        }
        self.reactants
            .iter()
            .all(|r| dyn_set.contains(r.species_id.as_str()))
            && self
                .products
                .iter()
                .all(|p| dyn_set.contains(p.species_id.as_str()))
    }
}

/// Extracted algebraic/rate rule summary (for DAE awareness).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModelRule {
    pub kind: String,
    pub variable: String,
    pub math: Option<MathExpr>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ScientificModel {
    pub id: String,
    pub name: Option<String>,
    pub compartments: BTreeMap<String, Compartment>,
    pub global_parameters: BTreeMap<String, f64>,
    pub global_parameter_units: BTreeMap<String, String>,
    pub unit_definitions: BTreeMap<String, UnitDim>,
    pub species: Vec<Species>,
    pub reactions: Vec<Reaction>,
    pub rules: Vec<ModelRule>,
    pub has_rules: bool,
    pub has_events: bool,
    pub has_delays: bool,
    pub has_stoichiometry_math: bool,
    pub non_integer_stoich_warnings: Vec<String>,
    pub function_definitions_inlined: usize,
}

/// Sparse column of rational stoichiometries `(dynamic_species_idx, net_stoich)`.
pub type SparseStoichCol = Vec<(usize, BigRational)>;

/// Dynamic sparse stoichiometric network: `(species_ids, exact_volume_weights, sparse_rxn_columns)`.
pub type DynamicSparseNetwork = (Vec<String>, Vec<BigRational>, Vec<SparseStoichCol>);

impl ScientificModel {
    pub fn classify(&self) -> ModelClass {
        if self.has_events || self.has_delays {
            return ModelClass::HybridOrDelay;
        }
        if self.compartments.values().any(|c| !c.constant) {
            return ModelClass::VariableVolumeCompartment;
        }
        if self.has_rules {
            return ModelClass::DaeWithRules;
        }
        if self.has_stoichiometry_math || !self.non_integer_stoich_warnings.is_empty() {
            return ModelClass::NonIntegerStoichiometry;
        }
        if self
            .species
            .iter()
            .any(|s| s.role == SpeciesRole::BoundaryClamped)
        {
            return ModelClass::OpenSystemBoundary;
        }
        ModelClass::PureCrnt
    }

    /// Returns `(dynamic_species_ids, exact_volume_weights, sparse_molar_stoich_columns)`.
    /// All quantities are exact `BigRational` parsed directly from XML/DSL strings.
    /// When species are in concentration units (`!has_only_substance_units`), their molar
    /// balance carries the exact compartment volume `V_comp`: `d(V_i [S_i])/dt = N_i · v`.
    /// Equivalently, in concentration coordinates `d[S_i]/dt = (1/V_i) N_i · v`, so a
    /// concentration conservation vector `c` satisfies `c^T (V^{-1} N) = 0`, whereas
    /// molar conservation `m` satisfies `m^T N = 0` (`m_i = c_i / V_i`).
    pub fn dynamic_sparse_network(&self) -> DynamicSparseNetwork {
        let dyn_species: Vec<&Species> = self
            .species
            .iter()
            .filter(|s| s.role == SpeciesRole::Dynamic)
            .collect();
        let idx_map: BTreeMap<&str, usize> = dyn_species
            .iter()
            .enumerate()
            .map(|(i, s)| (s.id.as_str(), i))
            .collect();

        let vol_weights: Vec<BigRational> = dyn_species
            .iter()
            .map(|s| {
                if s.has_only_substance_units {
                    BigRational::one()
                } else {
                    self.compartments
                        .get(&s.compartment)
                        .map(|c| c.size.clone())
                        .unwrap_or_else(BigRational::one)
                }
            })
            .collect();

        let mut sparse_rxns = Vec::with_capacity(self.reactions.len());
        for rxn in &self.reactions {
            let mut net: BTreeMap<usize, BigRational> = BTreeMap::new();
            for r in &rxn.reactants {
                if let Some(&i) = idx_map.get(r.species_id.as_str()) {
                    *net.entry(i).or_insert_with(BigRational::zero) -= &r.stoichiometry;
                }
            }
            for p in &rxn.products {
                if let Some(&i) = idx_map.get(p.species_id.as_str()) {
                    *net.entry(i).or_insert_with(BigRational::zero) += &p.stoichiometry;
                }
            }
            let sparse_vec: Vec<(usize, BigRational)> =
                net.into_iter().filter(|(_, q)| !q.is_zero()).collect();
            sparse_rxns.push(sparse_vec);
        }

        let ids = dyn_species.into_iter().map(|s| s.id.clone()).collect();
        (ids, vol_weights, sparse_rxns)
    }

    /// Build a variable -> `UnitDim` environment from SBML `<listOfUnitDefinitions>`
    /// and compartment/species/parameter unit annotations.
    pub fn build_unit_env(&self) -> BTreeMap<String, UnitDim> {
        let mut env = BTreeMap::new();
        for (id, comp) in &self.compartments {
            if let Some(ref u) = comp.units {
                if let Some(&dim) = self.unit_definitions.get(u) {
                    env.insert(id.clone(), dim);
                } else if let Some(dim) = UnitDim::from_sbml_kind(u, 0) {
                    env.insert(id.clone(), dim);
                }
            }
        }
        for sp in &self.species {
            if let Some(ref u) = sp.substance_units {
                let sub_dim = self
                    .unit_definitions
                    .get(u)
                    .copied()
                    .or_else(|| UnitDim::from_sbml_kind(u, 0));
                if let Some(sd) = sub_dim {
                    if sp.has_only_substance_units {
                        env.insert(sp.id.clone(), sd);
                    } else if let Some(&comp_dim) = env.get(&sp.compartment) {
                        env.insert(sp.id.clone(), sd.div(comp_dim));
                    } else {
                        env.insert(sp.id.clone(), sd);
                    }
                }
            }
        }
        for (pid, u) in &self.global_parameter_units {
            if let Some(&dim) = self.unit_definitions.get(u) {
                env.insert(pid.clone(), dim);
            } else if let Some(dim) = UnitDim::from_sbml_kind(u, 0) {
                env.insert(pid.clone(), dim);
            }
        }
        env
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decimal_exact_zero_ieee754_drift() {
        let q = parse_decimal_exact("0.1").unwrap();
        assert_eq!(q, BigRational::new(BigInt::from(1), BigInt::from(10)));
        let q2 = parse_decimal_exact("-2.5e-6").unwrap();
        assert_eq!(
            q2,
            BigRational::new(BigInt::from(-1), BigInt::from(400_000))
        );
        let q3 = parse_decimal_exact("3/7").unwrap();
        assert_eq!(q3, BigRational::new(BigInt::from(3), BigInt::from(7)));
    }
}
