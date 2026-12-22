//! Unified `.orgn` declarative scientific format parser, exact witness checker,
//! and multi-prover compiler emitting `.orgnc` bundles + Lean 4 (`OrganonKernel`) files.

use organon_cert::{verify_bundle_independent, CertificatePayload, OrganonBundle};
use organon_certgen::emit_buckingham_pi_module;
use organon_ir::parse_decimal_exact;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use thiserror::Error;

#[derive(Debug, Error)]
pub enum DslError {
    #[error("TOML parse error in .orgn file: {0}")]
    Toml(#[from] toml::de::Error),
    #[error("Exact rational error: {0}")]
    Decimal(String),
    #[error("Regime '{regime}' witness failed assumption '{assumption}': {expr}")]
    WitnessFailed {
        regime: String,
        assumption: String,
        expr: String,
    },
    #[error("Buckingham Pi group '{name}' is not dimensionless: {reason}")]
    BuckinghamFailed { name: String, reason: String },
    #[error("Unknown quantity '{0}' in buckingham_pi group")]
    UnknownQuantity(String),
    #[error("Invalid SI dimension key '{key}' in quantity '{quantity}' (allowed: L, M, T, I, Theta/Θ, N, J)")]
    InvalidDimensionKey { quantity: String, key: String },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OrgnFile {
    pub model: ModelHeader,
    #[serde(default)]
    pub regime: BTreeMap<String, RegimeSpec>,
    #[serde(default)]
    pub buckingham_pi: Option<BuckinghamPiSpec>,
    #[serde(default)]
    pub audit: Option<AuditSpec>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModelHeader {
    pub id: String,
    pub domain: String,
    #[serde(default = "default_tcb")]
    pub kernel_tcb: String,
    #[serde(default)]
    pub description: Option<String>,
}

fn default_tcb() -> String {
    "organon-kernel-0.8".to_string()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RegimeSpec {
    #[serde(default)]
    pub assumptions: Vec<AssumptionSpec>,
    /// Mandatory non-vacuity concrete rational witness: e.g. `{ Kn = "1/1000", Da = "1/50" }`.
    #[serde(default)]
    pub witness: BTreeMap<String, String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AssumptionSpec {
    pub id: String,
    #[serde(default)]
    pub ontology: Option<String>,
    /// Exact rational inequality/equality over witness variables: `"Kn <= 1/100"`, `"T == 310"`.
    pub expr: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BuckinghamPiSpec {
    pub quantities: Vec<QuantityDimSpec>,
    pub verify_groups: Vec<PiGroupSpec>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantityDimSpec {
    pub id: String,
    pub dim: BTreeMap<String, i64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PiGroupSpec {
    pub name: String,
    pub exponents: BTreeMap<String, i64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AuditSpec {
    #[serde(default)]
    pub checks: Vec<String>,
    #[serde(default)]
    pub falsify_against: Option<String>,
    #[serde(default)]
    pub risk_delta: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OrgnCompileOutput {
    pub model_id: String,
    pub domain: String,
    pub regimes_verified: Vec<String>,
    pub certificates: Vec<OrganonBundle>,
    pub lean_modules: Vec<(String, String)>,
}

pub fn parse_orgn(src: &str) -> Result<OrgnFile, DslError> {
    Ok(toml::from_str(src)?)
}

/// Evaluate an exact rational comparison expression `lhs op rhs` against the witness map.
fn eval_witness_expr(
    expr: &str,
    witness: &BTreeMap<String, num_rational::BigRational>,
) -> Result<bool, DslError> {
    let ops = ["<=", ">=", "==", "!=", "<", ">"];
    let mut found = None;
    for op in ops {
        if let Some((l, r)) = expr.split_once(op) {
            found = Some((l.trim(), op, r.trim()));
            break;
        }
    }
    let Some((lhs_s, op, rhs_s)) = found else {
        return Err(DslError::Decimal(format!(
            "Unsupported assumption predicate '{}'; expected lhs (<=|>=|==|!=|<|>) rhs",
            expr
        )));
    };
    let resolve = |tok: &str| -> Result<num_rational::BigRational, DslError> {
        if let Some(v) = witness.get(tok) {
            return Ok(v.clone());
        }
        parse_decimal_exact(tok).map_err(|e| DslError::Decimal(e.to_string()))
    };
    let lhs = resolve(lhs_s)?;
    let rhs = resolve(rhs_s)?;
    Ok(match op {
        "<=" => lhs <= rhs,
        ">=" => lhs >= rhs,
        "==" => lhs == rhs,
        "!=" => lhs != rhs,
        "<" => lhs < rhs,
        ">" => lhs > rhs,
        _ => unreachable!(),
    })
}

fn si_map_to_array(quantity_id: &str, m: &BTreeMap<String, i64>) -> Result<[i64; 7], DslError> {
    let mut out = [0i64; 7];
    let mut saw_theta = false;
    for (k, &v) in m {
        match k.as_str() {
            "L" => out[0] = v,
            "M" => out[1] = v,
            "T" => out[2] = v,
            "I" => out[3] = v,
            "Theta" | "Θ" => {
                if saw_theta {
                    return Err(DslError::InvalidDimensionKey {
                        quantity: quantity_id.to_string(),
                        key: format!("duplicate temperature key '{}'", k),
                    });
                }
                saw_theta = true;
                out[4] = v;
            }
            "N" => out[5] = v,
            "J" => out[6] = v,
            other => {
                return Err(DslError::InvalidDimensionKey {
                    quantity: quantity_id.to_string(),
                    key: other.to_string(),
                });
            }
        }
    }
    Ok(out)
}

/// Compile and verify an `.orgn` scientific specification:
///   1. Checks EVERY regime's concrete witness with exact rational arithmetic (anti-vacuity!)
///   2. Compiles & cross-verifies all Buckingham Π groups into `.orgnc` + Lean 4 modules.
pub fn compile_orgn(orgn: &OrgnFile, tcb_hash: &str) -> Result<OrgnCompileOutput, DslError> {
    let mut regimes_verified = Vec::new();
    for (rname, rspec) in &orgn.regime {
        let mut w_map = BTreeMap::new();
        for (k, v_str) in &rspec.witness {
            let q = parse_decimal_exact(v_str).map_err(|e| DslError::Decimal(e.to_string()))?;
            w_map.insert(k.clone(), q);
        }
        for a in &rspec.assumptions {
            if !eval_witness_expr(&a.expr, &w_map)? {
                return Err(DslError::WitnessFailed {
                    regime: rname.clone(),
                    assumption: a.id.clone(),
                    expr: a.expr.clone(),
                });
            }
        }
        regimes_verified.push(rname.clone());
    }

    let mut certificates = Vec::new();
    let mut lean_modules = Vec::new();

    if let Some(ref bpi) = orgn.buckingham_pi {
        let mut q_map: BTreeMap<&str, [i64; 7]> = BTreeMap::new();
        for q in &bpi.quantities {
            q_map.insert(q.id.as_str(), si_map_to_array(&q.id, &q.dim)?);
        }

        for group in &bpi.verify_groups {
            let mut pairs = Vec::new();
            for (qid, &exp) in &group.exponents {
                let &dims = q_map
                    .get(qid.as_str())
                    .ok_or_else(|| DslError::UnknownQuantity(qid.clone()))?;
                pairs.push((dims, exp));
            }
            let bundle = OrganonBundle::seal(
                format!("{}_{}", orgn.model.id, group.name),
                tcb_hash.to_string(),
                CertificatePayload::BuckinghamPi {
                    quantities: pairs.clone(),
                },
            );
            verify_bundle_independent(&bundle).map_err(|reason| DslError::BuckinghamFailed {
                name: group.name.clone(),
                reason,
            })?;
            let lean_src = emit_buckingham_pi_module(&orgn.model.id, &group.name, &pairs);
            lean_modules.push((format!("Buckingham_{}.lean", group.name), lean_src));
            certificates.push(bundle);
        }
    }

    Ok(OrgnCompileOutput {
        model_id: orgn.model.id.clone(),
        domain: orgn.model.domain.clone(),
        regimes_verified,
        certificates,
        lean_modules,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compiles_biophysics_orgn_and_rejects_contradictory_witness() {
        let src = r#"
[model]
id = "glycolysis_diffusion_coupled"
domain = "biophysics"

[regime.non_relativistic_dilute]
assumptions = [
  { id = "phys.continuum_limit",   ontology = "PATO:0001025", expr = "Kn <= 1/100" },
  { id = "bio.well_mixed_cytosol", ontology = "SBO:0000012",  expr = "Da <= 1/10" },
  { id = "thermo.isothermal_310K", ontology = "CODATA:T",     expr = "T == 310" }
]
witness = { Kn = "1/1000", Da = "1/50", T = "310" }

[buckingham_pi]
quantities = [
  { id = "L", dim = { L = 1 } },
  { id = "D", dim = { L = 2, T = -1 } },
  { id = "k", dim = { T = -1 } }
]
verify_groups = [
  { name = "Damkohler", exponents = { k = 1, L = 2, D = -1 } }
]
"#;
        let parsed = parse_orgn(src).unwrap();
        let out = compile_orgn(&parsed, "tcb_test").unwrap();
        assert_eq!(out.regimes_verified.len(), 1);
        assert_eq!(out.certificates.len(), 1);

        // Contradictory witness (Kn = 1/2 violates Kn <= 1/100) MUST fail to compile!
        let bad = src.replace("1/1000", "1/2");
        let parsed_bad = parse_orgn(&bad).unwrap();
        assert!(compile_orgn(&parsed_bad, "tcb_test").is_err());
    }
}
