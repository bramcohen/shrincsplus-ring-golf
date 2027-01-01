#!/usr/bin/env python3
"""Overlay every supplier onto int3-signer (1e14956398), apply all planned cuts
with zero overlap, measure per-family minsyntax, and run ReaderPack41 Mode S2 coarse_ext."""
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

REPO = Path("/Users/bram/ring-fts-project/gemini-g1/pub-wt")
sys.path.insert(0, str(REPO / "tools"))
import build
from measure_full_scope_2752 import BlobReader, classify_family, git, tree_src_map


def overlay_supplier(base_map, base_rev, ref):
    """Overlay only files added/modified on (merge_base(base_rev, ref)..ref) onto a copy of base_map,
    WITHOUT reverting files modified in (merge_base..base_rev) unless ref also touched them."""
    mb = git("merge-base", base_rev, ref).strip()
    smap = tree_src_map(ref)
    out = git("diff", "--name-status", mb, ref, "--", "src/")
    added_or_mod = []
    over = dict(base_map)
    for line in out.splitlines():
        parts = line.split("\t")
        st, path = parts[0], parts[-1]
        if not path.endswith(".lean"):
            continue
        mod = path[4:-5].replace("/", ".")
        if st == "D":
            continue
        # Do not clobber Images2752 / SignLogCode2752 / Uniform2752SecurityImages2752 on int3-signer
        if mod in ("Images2752", "LegacyImages2752", "Uniform2752FinalAssembly2752"):
            continue
        if mod in smap:
            over[mod] = smap[mod]
            added_or_mod.append(mod)
    return over, added_or_mod


def closure(src_map, roots, reader):
    seen = {}
    stack = [r for r in roots if r in src_map]
    while stack:
        mod = stack.pop()
        if mod in seen or mod not in src_map:
            continue
        sha = src_map[mod]
        sz, imps = reader.info(sha)
        # Rewrite LegacyImages2752 -> Images2752 just as in int3-signer integration
        fixed_imps = tuple("Images2752" if i == "LegacyImages2752" else i for i in imps)
        seen[mod] = (sha, sz, fixed_imps)
        for imp in fixed_imps:
            if imp in src_map and imp not in seen:
                stack.append(imp)
    return seen


def main():
    reader = BlobReader()
    base_rev = "1e149563989056e0a122bc10000cb6e5429d3346"
    base_map = tree_src_map(base_rev)
    base_cl = closure(base_map, ["SignLogCompleteAssembly2752"], reader)

    print(f"BASE int3-signer: {len(base_cl):,d} mods | {sum(v[1] for v in base_cl.values()):,d} B ({sum(v[1] for v in base_cl.values())/1048576:.3f} MiB)")

    # Let's check each supplier overlaid onto base_map individually vs base_cl, AND cumulatively!
    supplier_specs = [
        ("1. Reader bounds/nonce/grid (astra-w22-nonce @ 90e738c019)", "origin/bramcohen/astra-w22-nonce", None),
        ("2. Reader measure/owner (astra-w21-measure @ c4d804516f)", "origin/bramcohen/astra-w21-measure", None),
        ("3. Reader ft/fs/fb UpperFacts (astra-w17-reader-calls @ a4561e2197)", "origin/bramcohen/astra-w17-reader-calls", None),
        ("4. Reader off-table gate (astra-w17-reader-gate @ e865aa3708)", "origin/bramcohen/astra-w17-reader-gate", None),
        ("5. Reader fo OwnerFacts (astra-w19-r3o @ 37e1044fca)", "origin/bramcohen/astra-w19-r3o", None),
        ("6. Reader cheap inputs (neon-2-reader-cheap-inputs @ b6e722164f)", "origin/bramcohen/neon-2-reader-cheap-inputs", ["Uniform2752ReaderCheapInputs2752"]),
        ("7. Heavy 3.1 Sweep16/32/64 + PriceEight + B1-A", "origin/bramcohen/neon-1-PriceEightReady2752", ["PriceEightReady2752", "PeakEightReady2752", "BracketEightReady2752"]),
        ("7b. Heavy 3.1 Sweep16", "origin/bramcohen/neon-1-Sweep16Ready2752", ["Sweep16Ready2752"]),
        ("7c. Heavy 3.1 Sweep32", "origin/bramcohen/neon-1-Sweep32Ready2752", ["Sweep32Ready2752"]),
        ("7d. Heavy 3.1 Sweep64", "origin/bramcohen/neon-1-Sweep64Ready2752", ["Sweep64Ready2752"]),
        ("8. Heavy 3.2+3.3 S1b engine + q=30 (neon-1-heavy-s1b @ b06d191bb6)", "origin/bramcohen/neon-1-heavy-s1b", None),
        ("9. Heavy 3.4 finalDate all 408 cells (neon-1-heavy-finaldate @ cf3a52a468)", "origin/bramcohen/neon-1-heavy-finaldate", ["HeavyFinalDate2752"]),
        ("10. Low 6.1 rows+terminal (neon-2-low-rows-terminal @ 4a495fcaa1)", "origin/bramcohen/neon-2-low-rows-terminal", ["SourceLowBridge2752", "SourceLowLoad06_2752"]),
        ("11. Low 6.2 joint (astra-w23-m1-joint @ 40a0e93077)", "origin/bramcohen/astra-w23-m1-joint", None),
        ("11b. Low 6.2 joint prefix (neon-1-joint-prefix @ d40fad05ed)", "origin/bramcohen/neon-1-joint-prefix", None),
        ("12. Low 6.3 late C4+.1-3 (neon-3-latefast-c43 @ 1aa321e3cd)", "origin/bramcohen/neon-3-latefast-c43", ["Uniform2752LateProductFastDP", "Uniform2752LateProductFastDPCheck", "Uniform2752LateFormulaCore"]),
        ("12b. Low 6.3 late FastEnd (neon-3-LateFastEndDP @ 03efc2b27c)", "origin/bramcohen/neon-3-LateFastEndDP", None),
        ("13. W12 Cert 7.7 termination (w12-cap-walk @ df3dfa691a)", "origin/bramcohen/w12-cap-walk", None),
        ("13b. W12 Cert 7.7 reserve (w12-cap-reserve @ ccebffd663)", "origin/bramcohen/w12-cap-reserve", None),
        ("14. W12 Cert 7.8 moment (w12-cap-rate @ d4afffb0a2)", "origin/bramcohen/w12-cap-rate", None),
    ]

    print("\n--- ISOLATED OVERLAY ONTO int3-signer (each supplier measured against int3-signer base_map) ---")
    cum_map = dict(base_map)
    cum_roots = ["SignLogCompleteAssembly2752"]

    for label, ref, explicit_roots in supplier_specs:
        over_one, touched = overlay_supplier(base_map, base_rev, ref)
        roots_one = explicit_roots if explicit_roots else touched
        cl_one = closure(over_one, roots_one, reader)
        inc_one = [m for m in cl_one if m not in base_cl]
        inc_b_one = sum(cl_one[m][1] for m in inc_one)

        # Also update cumulative overlay
        cum_map, touched_cum = overlay_supplier(cum_map, base_rev, ref)
        cum_roots.extend(explicit_roots if explicit_roots else touched_cum)
        cl_cum = closure(cum_map, cum_roots, reader)
        print(f"  {label:68s} | iso: +{len(inc_one):4d} mods (+{inc_b_one:10,d} B) | cum: {len(cl_cum):6,d} mods ({sum(v[1] for v in cl_cum.values()):11,d} B)")

    # Add Ready2752 probes
    ready_refs = [
        r.strip()
        for r in git("for-each-ref", "--format=%(refname:short)", "refs/remotes/origin/bramcohen/*Ready2752*").splitlines()
        if r.strip()
    ]
    for ref in sorted(ready_refs):
        cum_map, touched_cum = overlay_supplier(cum_map, base_rev, ref)
        cum_roots.extend(touched_cum)
    cl_cum = closure(cum_map, cum_roots, reader)
    print(f"  + All {len(ready_refs)} *Ready2752 probes overlaid onto int3-signer              | cum: {len(cl_cum):6,d} mods ({sum(v[1] for v in cl_cum.values()):11,d} B = {sum(v[1] for v in cl_cum.values())/1048576:.3f} MiB)")

    # Check what BIG modules (>100 KB) entered cl_cum outside base_cl!
    added_all = [m for m in cl_cum if m not in base_cl]
    added_by_fam = defaultdict(lambda: [0, 0])
    for m in added_all:
        f = classify_family(m)
        added_by_fam[f][0] += 1
        added_by_fam[f][1] += cl_cum[m][1]
    print("\n--- INCREMENTAL SUPPLIER MODULES OVER int3-signer BY FAMILY ---")
    for f in sorted(added_by_fam):
        print(f"  {f:26s}: +{added_by_fam[f][0]:4d} mods | +{added_by_fam[f][1]:10,d} B (+{added_by_fam[f][1]/1048576:6.3f} MiB)")

    big_added = sorted([(cl_cum[m][1], m) for m in added_all if cl_cum[m][1] >= 100000], reverse=True)
    print("\n--- TOP >100 KB MODULES PULLED IN BY SUPPLIERS (check for dead cones like Sieve ColData / Late Costs!) ---")
    for sz, m in big_added[:30]:
        print(f"  {sz:10,d} B : {m}")

    reader.close()


if __name__ == "__main__":
    main()
