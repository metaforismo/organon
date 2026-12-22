//! Client-side WebAssembly API for zero-server browser auditing of SBML, `.orgn`, and `.orgnc`.
//! Scientists can drag-and-drop proprietary pharmaceutical or laboratory models directly into
//! the browser with zero network transmission and receive exact verification in < 100 ms.

use num_traits::Zero;
use organon_cegis::{synthesize_minimal_mechanism_repairs, ObservedPhenomenon};
use organon_cert::{verify_bundle_independent, CertificatePayload, OrganonBundle};
use organon_certgen::{scale_sparse_rxns_to_int, sparse_left_nullspace_int};
use organon_dsl::{compile_orgn, parse_orgn};
use organon_sbml::parse_sbml;
use organon_sym::{
    audit_boundary_positivity, compute_thomas_witness,
    jacobian_dim::{audit_model_dimensions, extract_conservative_interaction_graph},
};
use organon_thermo::{audit_model_second_law, audit_model_wegscheider};
use serde_json::json;
use wasm_bindgen::prelude::*;

/// Audit an SBML XML string 100% client-side and return structured JSON with `.orgnc` hashes.
#[wasm_bindgen]
pub fn audit_sbml_json(xml: &str) -> String {
    let model = match parse_sbml(xml) {
        Ok(m) => m,
        Err(e) => return json!({ "ok": false, "error": e.to_string() }).to_string(),
    };
    let class = model.classify();
    let (dyn_sp, _, sparse_rxns_q) = model.dynamic_sparse_network();
    let (sparse_rxns_int, _) = scale_sparse_rxns_to_int(&sparse_rxns_q);
    let cons_basis = sparse_left_nullspace_int(dyn_sp.len(), &sparse_rxns_int);

    let eqs: Vec<String> = cons_basis
        .iter()
        .map(|c| {
            let terms: Vec<String> = c
                .iter()
                .filter(|(_, v)| !v.is_zero())
                .map(|(i, v)| format!("{}*[{}]", v, dyn_sp[*i]))
                .collect();
            format!("{} = const", terms.join(" + "))
        })
        .collect();

    let rxns_str: Vec<Vec<(usize, String)>> = sparse_rxns_int
        .iter()
        .map(|r| r.iter().map(|(i, v)| (*i, v.to_string())).collect())
        .collect();

    let tcb_tag = format!("organon-kernel-{}", env!("CARGO_PKG_VERSION"));
    let mut cert_hashes = Vec::new();
    let mut cert_errors = Vec::new();
    for (k, c_vec) in cons_basis.iter().enumerate() {
        let b = OrganonBundle::seal(
            format!("{}_cons_{}", model.id, k),
            tcb_tag.clone(),
            CertificatePayload::SparseConservation {
                n_dynamic: dyn_sp.len(),
                sparse_rxns: rxns_str.clone(),
                conservation_vec: c_vec.iter().map(|(i, v)| (*i, v.to_string())).collect(),
            },
        );
        match verify_bundle_independent(&b) {
            Ok(()) => cert_hashes.push(b.content_blake3),
            Err(e) => cert_errors.push(format!("{}: {}", b.model_id, e)),
        }
    }

    let pos_bugs = audit_boundary_positivity(&model);
    let dim_diags = audit_model_dimensions(&model);
    let thermo = audit_model_second_law(&model);
    let weg = audit_model_wegscheider(&model);
    let (jac_sp, edges, ambig) = extract_conservative_interaction_graph(&model);
    let thomas = compute_thomas_witness(jac_sp.len(), &edges);

    json!({
        "ok": cert_errors.is_empty(),
        "model_id": model.id,
        "model_class": format!("{:?}", class),
        "total_species": model.species.len(),
        "dynamic_species": dyn_sp.len(),
        "reactions": model.reactions.len(),
        "function_definitions_inlined": model.function_definitions_inlined,
        "conservation_laws": eqs,
        "second_law_farkas": thermo,
        "wegscheider": weg,
        "positivity_bugs": pos_bugs,
        "dimensional_diagnostics": dim_diags,
        "thomas": {
            "is_dag": thomas.is_dag,
            "no_negative_cycles": thomas.no_negative_cycles,
            "ambiguous_edges": ambig
        },
        "verified_cert_hashes": cert_hashes,
        "cert_errors": cert_errors
    })
    .to_string()
}

/// Compile and verify a `.orgn` specification 100% client-side.
#[wasm_bindgen]
pub fn compile_orgn_json(src: &str) -> String {
    let tcb_tag = format!("organon-kernel-{}", env!("CARGO_PKG_VERSION"));
    match parse_orgn(src).and_then(|o| compile_orgn(&o, &tcb_tag)) {
        Ok(out) => json!({
            "ok": true,
            "model_id": out.model_id,
            "domain": out.domain,
            "regimes_verified": out.regimes_verified,
            "certificates": out.certificates
        })
        .to_string(),
        Err(e) => json!({ "ok": false, "error": e.to_string() }).to_string(),
    }
}

/// Independently cross-verify any `.orgnc` certificate JSON string in the browser (< 1 ms).
#[wasm_bindgen]
pub fn verify_orgnc_json(raw: &str) -> String {
    if let Ok(bundle) = serde_json::from_str::<OrganonBundle>(raw) {
        return match verify_bundle_independent(&bundle) {
            Ok(()) => json!({ "ok": true, "verified_count": 1, "blake3": bundle.content_blake3 })
                .to_string(),
            Err(e) => json!({ "ok": false, "error": e }).to_string(),
        };
    }
    match serde_json::from_str::<Vec<OrganonBundle>>(raw) {
        Ok(bundles) => {
            for b in &bundles {
                if let Err(e) = verify_bundle_independent(b) {
                    return json!({ "ok": false, "error": e }).to_string();
                }
            }
            json!({ "ok": true, "verified_count": bundles.len() }).to_string()
        }
        Err(e) => json!({ "ok": false, "error": e.to_string() }).to_string(),
    }
}

/// Suggest minimal CEGIS regulatory repairs directly in the browser.
#[wasm_bindgen]
pub fn cegis_repair_sbml_json(xml: &str, observed: &str, top_k: usize) -> String {
    let model = match parse_sbml(xml) {
        Ok(m) => m,
        Err(e) => return json!({ "ok": false, "error": e.to_string() }).to_string(),
    };
    let obs = match observed {
        "oscillations" => ObservedPhenomenon::SustainedOscillations,
        "bistability" => ObservedPhenomenon::Bistability,
        _ => return json!({ "ok": false, "error": "observed must be 'oscillations' or 'bistability'" }).to_string(),
    };
    let (dyn_sp, edges, _) = extract_conservative_interaction_graph(&model);
    let repairs = synthesize_minimal_mechanism_repairs(&dyn_sp, &edges, obs, top_k.min(64));
    json!({ "ok": true, "repairs": repairs }).to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wasm_api_audits_sbml_cleanly() {
        let xml = r#"<sbml level="2" version="4"><model id="t"><listOfCompartments><compartment id="c" size="1"/></listOfCompartments><listOfSpecies><species id="A" compartment="c"/><species id="B" compartment="c"/></listOfSpecies><listOfReactions><reaction id="r1" reversible="false"><listOfReactants><speciesReference species="A"/></listOfReactants><listOfProducts><speciesReference species="B"/></listOfProducts></reaction></listOfReactions></model></sbml>"#;
        let out: serde_json::Value = serde_json::from_str(&audit_sbml_json(xml)).unwrap();
        assert_eq!(out["ok"], true);
        assert_eq!(out["conservation_laws"].as_array().unwrap().len(), 1);
    }
}
