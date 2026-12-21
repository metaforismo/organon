#!/usr/bin/env python3
"""Reproducible EMBL-EBI Curated BioModels SBML Fetcher (120+ models, concurrent + SHA-256 manifest).

Usage:
    python3 demos/biomodels/fetch_biomodels.py --count 125 --out-dir /tmp/biomodels_125
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import pathlib
import urllib.request


def fetch_one(idx: int, out_dir: pathlib.Path, resume: bool = False) -> dict | None:
    mid = f"BIOMD{idx:010d}"
    dest = out_dir / f"{mid}.xml"
    if resume and dest.exists() and dest.stat().st_size > 100:
        xml_bytes = dest.read_bytes()
        if b"<sbml" in xml_bytes[:4096]:
            return {
                "biomodel_id": mid,
                "title": mid,
                "filename": f"{mid}.xml",
                "bytes": len(xml_bytes),
                "sha256": hashlib.sha256(xml_bytes).hexdigest(),
            }
    meta_url = f"https://www.ebi.ac.uk/biomodels/{mid}?format=json"
    try:
        req = urllib.request.Request(meta_url, headers={"User-Agent": "organon-audit/1.2"})
        with urllib.request.urlopen(req, timeout=20) as r:
            meta = json.loads(r.read().decode())
        main_files = meta.get("files", {}).get("main", [])
        if not main_files:
            return None
        fname = main_files[0].get("name") or f"{mid}_url.xml"
        dl_url = f"https://www.ebi.ac.uk/biomodels/model/download/{mid}?filename={fname}"
        req2 = urllib.request.Request(dl_url, headers={"User-Agent": "organon-audit/1.2"})
        with urllib.request.urlopen(req2, timeout=25) as r2:
            xml_bytes = r2.read()
        if b"<sbml" not in xml_bytes[:4096]:
            return None
        dest.write_bytes(xml_bytes)
        return {
            "biomodel_id": mid,
            "title": meta.get("name", ""),
            "filename": fname,
            "bytes": len(xml_bytes),
            "sha256": hashlib.sha256(xml_bytes).hexdigest(),
        }
    except Exception:
        return None


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=125)
    ap.add_argument("--max-id", type=int, default=160)
    ap.add_argument("--out-dir", type=pathlib.Path, required=True)
    ap.add_argument("--manifest", type=pathlib.Path, default=None)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(fetch_one, i, args.out_dir, args.resume) for i in range(1, args.max_id + 1)]
        for fut in concurrent.futures.as_completed(futs):
            rec = fut.result()
            if rec is not None:
                results.append(rec)

    results.sort(key=lambda r: r["biomodel_id"])
    if args.count > 0:
        results = results[: args.count]
    # Keep only the selected `count` XML files in out_dir
    keep = {f"{r['biomodel_id']}.xml" for r in results}
    for p in args.out_dir.glob("BIOMD*.xml"):
        if p.name not in keep:
            p.unlink()

    if args.manifest is not None:
        args.manifest.parent.mkdir(parents=True, exist_ok=True)
        args.manifest.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")

    total_kb = sum(r["bytes"] for r in results) / 1024.0
    print(f"Fetched {len(results)} curated EMBL-EBI BioModels ({total_kb:.1f} KB total) -> {args.out_dir}")


if __name__ == "__main__":
    main()
