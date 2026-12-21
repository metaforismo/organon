#!/usr/bin/env python3
"""Minimal zero-dependency reproducer for EMBL-EBI BioModels BIOMD0000000109 (Haberichter2007).

Demonstrates directly on the raw SBML XML that two irreversible reactions contain
copy-paste species typos in their <kineticLaw>:
  - rxnY106 consumes `pRbY11` (stoichiometry -1) using rate proportional to `pRbY10`
  - rxnY127 consumes `Cdk2Y012` (stoichiometry -1) using rate proportional to `Cdk2Y102`

When the consumed species starts at 0 while the mistyped species is positive,
d[pRbY11]/dt < 0 and d[Cdk2Y012]/dt < 0, driving physical concentrations strictly negative.

Usage:
  python3 demos/biomodels/reproduce_biomd109_bug.py [path/to/BIOMD0000000109.xml]
"""

from __future__ import annotations

import pathlib
import sys
import urllib.request
import xml.etree.ElementTree as ET

BIOMD109_URL = "https://www.ebi.ac.uk/biomodels/model/download/BIOMD0000000109?filename=BIOMD0000000109_url.xml"


def local(tag: str) -> str:
    return tag.split("}")[-1] if "}" in tag else tag


def find_line(xml_text: str, needle: str) -> int:
    for i, line in enumerate(xml_text.splitlines(), 1):
        if needle in line:
            return i
    return -1


def main() -> None:
    if len(sys.argv) > 1:
        path = pathlib.Path(sys.argv[1])
        xml_text = path.read_text(encoding="utf-8")
    else:
        default_cache = pathlib.Path("/tmp/biomodels_all/BIOMD0000000109.xml")
        if default_cache.exists():
            xml_text = default_cache.read_text(encoding="utf-8")
        else:
            print(f"Downloading BIOMD0000000109 from EMBL-EBI...")
            with urllib.request.urlopen(BIOMD109_URL, timeout=30) as resp:
                xml_text = resp.read().decode("utf-8")

    root = ET.fromstring(xml_text)
    for rxn_id, expected_sp, wrong_sp in [
        ("rxnY106", "pRbY11", "pRbY10"),
        ("rxnY127", "Cdk2Y012", "Cdk2Y102"),
    ]:
        line_no = find_line(xml_text, f'id="{rxn_id}"')
        rxn = next(
            e for e in root.iter() if local(e.tag) == "reaction" and e.attrib.get("id") == rxn_id
        )
        reactants = [
            sr.attrib["species"]
            for ch in rxn
            if local(ch.tag) == "listOfReactants"
            for sr in ch
            if local(sr.tag) == "speciesReference"
        ]
        kl = next(ch for ch in rxn if local(ch.tag) == "kineticLaw")
        kl_vars = sorted({(ci.text or "").strip() for ci in kl.iter() if local(ci.tag) == "ci"})
        print(f"=== BIOMD0000000109 :: {rxn_id} (XML line {line_no}) ===")
        print(f"  <listOfReactants> : {reactants}")
        print(f"  <kineticLaw> vars : {kl_vars}")
        assert expected_sp in reactants, f"{expected_sp} should be reactant"
        assert expected_sp not in kl_vars, f"{expected_sp} unexpectedly present in kineticLaw"
        assert wrong_sp in kl_vars, f"{wrong_sp} unexpectedly absent from kineticLaw"
        print(
            f"  CONFIRMED TYPO    : consumes `{expected_sp}` (absent from rate law!) using `{wrong_sp}` -> "
            f"at [{expected_sp}]=0, [{wrong_sp}]=1: v > 0 => d[{expected_sp}]/dt < 0 (negative concentration!)\n"
        )


if __name__ == "__main__":
    main()
