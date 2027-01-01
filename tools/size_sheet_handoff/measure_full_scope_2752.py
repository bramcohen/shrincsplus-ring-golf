#!/usr/bin/env python3
"""Exact Git-tree deduplicated full-scope size & file-count measurement for 2752.

Zero Lean / Lake calls. Reads all Git trees and blobs via persistent `git cat-file --batch`.
"""
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

REPO = Path("/Users/bram/ring-fts-project/gemini-g1/pub-wt")
sys.path.insert(0, str(REPO / "tools"))
import build  # uses build.header_imports


def git(*args):
    return subprocess.check_output(["git", "-C", str(REPO), *args], text=True)


class BlobReader:
    def __init__(self):
        self.p = subprocess.Popen(
            ["git", "-C", str(REPO), "cat-file", "--batch"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        )
        self.cache_meta = {}  # sha -> (size, deps)

    def info(self, sha):
        if sha in self.cache_meta:
            return self.cache_meta[sha]
        self.p.stdin.write((sha + "\n").encode())
        self.p.stdin.flush()
        hdr = self.p.stdout.readline().decode().split()
        sz = int(hdr[2])
        data = self.p.stdout.read(sz)
        self.p.stdout.read(1)
        imps = tuple(build.header_imports(data.decode("utf-8", errors="replace")))
        self.cache_meta[sha] = (sz, imps)
        return sz, imps

    def raw(self, sha):
        self.p.stdin.write((sha + "\n").encode())
        self.p.stdin.flush()
        hdr = self.p.stdout.readline().decode().split()
        sz = int(hdr[2])
        data = self.p.stdout.read(sz)
        self.p.stdout.read(1)
        return data

    def close(self):
        self.p.stdin.close()
        self.p.wait()


def tree_src_map(rev):
    out = git("ls-tree", "-r", rev, "src/")
    m = {}
    for line in out.splitlines():
        if not line.endswith(".lean"):
            continue
        meta, path = line.split("\t", 1)
        sha = meta.split()[2]
        mod = path[4:-5].replace("/", ".")
        m[mod] = sha
    return m


def closure_on_map(src_map, roots, reader):
    seen = {}
    stack = [r for r in roots if r in src_map]
    while stack:
        mod = stack.pop()
        if mod in seen or mod not in src_map:
            continue
        sha = src_map[mod]
        sz, imps = reader.info(sha)
        seen[mod] = (sha, sz, imps)
        for imp in imps:
            if imp in src_map and imp not in seen:
                stack.append(imp)
    return seen


def diff_added_modified_mods(base_rev, tip_rev):
    mb = git("merge-base", base_rev, tip_rev).strip()
    out = git("diff", "--name-status", mb, tip_rev, "--", "src/")
    mods = []
    for line in out.splitlines():
        parts = line.split("\t")
        st, path = parts[0], parts[-1]
        if st != "D" and path.endswith(".lean"):
            mods.append(path[4:-5].replace("/", "."))
    return mb, mods


def classify_family(m):
    if m.startswith("Uniform2752FinalPProductRankCert"):
        return "G1.RankCert"
    if m.startswith("Uniform2752FinalPProduct") or m.startswith("ProductScalar"):
        return "G1.Product"
    if m.startswith("Alias29Check"):
        return "G9.Alias29Check"
    if m.startswith("Alias29CachedRows") or m.startswith("ShrinkCache"):
        return "G9.CachedRows"
    if m.startswith("Uniform2754Load"):
        return "G9.LegacyLoad"
    if m.startswith("Uniform2754PairedHigh"):
        return "G2.PairedHigh"
    if m.startswith("Uniform2754PairedLow"):
        return "G9.PairedLow"
    if "RimArithmetic" in m:
        return "G9.RimArithmetic"
    if "InteriorBandSieve" in m or "RetainedFront" in m or m.startswith("Uniform2752S1b") or m.startswith("Uniform2752Large") or m.startswith("Heavy") or "Sweep" in m:
        return "G2.Heavy+Sieve"
    if "Late" in m or m.startswith("Alias29End") or "Incomplete" in m:
        return "G6.Late+End"
    if "Interior" in m:
        return "G5.Interior+Joint"
    if "Retain" in m or m.startswith("SourceLow"):
        return "G4.Retain+Source"
    if any(k in m for k in ("Reader", "Nonce", "R3u", "R3o", "InstalledGrid", "SignMenu")):
        return "G3.Reader+Nonce"
    if m.startswith("Sign") or m.startswith("HT3") or m.startswith("Top2752") or "Verifier" in m or "Keygen" in m or "Image" in m:
        return "G7+G8.Signer+Images"
    return "G9.Shared+Chain+Alias29"


def main():
    reader = BlobReader()

    # 1. Base: int3-signer (1e14956398)
    base_rev = "1e149563989056e0a122bc10000cb6e5429d3346"
    base_map = tree_src_map(base_rev)
    base_cl = closure_on_map(base_map, ["SignLogCompleteAssembly2752"], reader)
    print(f"1. BASE int3-signer (SignLogCompleteAssembly2752 @ {base_rev[:10]}):")
    print(f"   modules = {len(base_cl):,d} | bytes = {sum(v[1] for v in base_cl.values()):,d} B ({sum(v[1] for v in base_cl.values())/1048576:.3f} MiB)")

    # Breakdown of base_cl by family
    fam_base = defaultdict(lambda: [0, 0])
    for m, (_, sz, _) in base_cl.items():
        fam_base[classify_family(m)][0] += 1
        fam_base[classify_family(m)][1] += sz
    for f in sorted(fam_base):
        print(f"     {f:26s}: {fam_base[f][0]:5d} mods | {fam_base[f][1]:11,d} B ({fam_base[f][1]/1048576:6.3f} MiB)")

    # 2. Check specific cut target presence inside base_cl!
    print("\n2. EXACT PRESENCE OF PLANNED CUT TARGETS INSIDE int3-signer CLOSURE:")
    unchosen_7 = ("Cell6_16", "Cell7_16", "Cell8_16", "Cell9_32", "Cell10_32", "Cell11_32", "Cell26_32", "GBankQ7", "GBankQ8")
    part0_mods = [m for m in base_cl if any(u in m for u in unchosen_7) or m.startswith("Uniform2752FinalPRootCostV4")]
    c1a_mods = [m for m in base_cl if re.match(r"Uniform2752FinalPProductCell(1[2-9]|2[0-5])_32Step(C[2-9]|D|E|F)", m)]
    c1b_mods = [m for m in base_cl if re.match(r"Uniform2752FinalPProductCell\d+_(16|32)StepB", m)]
    c1c_mods = [m for m in base_cl if re.match(r"Uniform2752FinalPProductCell\d+_(16|32)StepG$", m)]
    c1e_defs = [m for m in base_cl if re.match(r"Uniform2752FinalPProduct(Cell\d+_(16|32)Defs|ScalarCells[A-E])$", m)]
    c2_load = [m for m in base_cl if m.startswith("Uniform2754Load")]
    c3_check = [m for m in base_cl if re.match(r"Alias29Check\d+[A-Z]", m)]
    c6_ph = [m for m in base_cl if m.startswith("Uniform2754PairedHigh")]
    c8_rc = [m for m in base_cl if m.startswith("Uniform2752FinalPProductRankCertK")]
    b6_2 = [m for m in base_cl if m == "Alias29CachedRows"]
    b6_5_dead_rev = "e66a6a04659c07b6f657f3fe07ab9bf2e56bbb55"

    for label, ms in [
        ("Part 0 unchosen 7 Product cells", part0_mods),
        ("C1a u=32 StepC2../D/E/F (q=12..25)", c1a_mods),
        ("C1b StepB* files", c1b_mods),
        ("C1c StepG files", c1c_mods),
        ("C1e Cell*Defs + ScalarCellsA..E", c1e_defs),
        ("C2 Uniform2754Load*", c2_load),
        ("C3 Alias29Check{01..28}*", c3_check),
        ("C6 PairedHigh*", c6_ph),
        ("C8 RankCertK*", c8_rc),
        ("B6-2 Alias29CachedRows", b6_2),
    ]:
        print(f"   {label:38s}: {len(ms):4d} mods | {sum(base_cl[m][1] for m in ms):10,d} B")

    # Also check ALL StepC..F u=32 files in q=12..25 to match C1a's exact 98-file list!
    c1a_all_cf = [m for m in base_cl if re.match(r"Uniform2752FinalPProductCell(1[2-9]|2[0-5])_32Step[CDEF]", m)]
    print(f"   C1a ALL u=32 Step[C-F]* (q=12..25)    : {len(c1a_all_cf):4d} mods | {sum(base_cl[m][1] for m in c1a_all_cf):10,d} B")

    # 3. Measure EVERY supplier branch's incremental deduplicated closure over running union!
    union_mods = {m: (sha, sz) for m, (sha, sz, _) in base_cl.items()}

    suppliers = [
        ("Reader: astra-w22-nonce (bounds/pool/grid)", "origin/bramcohen/astra-w22-nonce"),
        ("Reader: astra-w21-measure (owner coverage)", "origin/bramcohen/astra-w21-measure"),
        ("Reader: astra-w17-reader-calls (ft/fs/fb UpperFacts)", "origin/bramcohen/astra-w17-reader-calls"),
        ("Reader: astra-w17-reader-gate (off-table gate)", "origin/bramcohen/astra-w17-reader-gate"),
        ("Reader: astra-w19-r3o (fo OwnerFacts)", "origin/bramcohen/astra-w19-r3o"),
        ("Reader: neon-2-reader-cheap-inputs", "origin/bramcohen/neon-2-reader-cheap-inputs"),
        ("Heavy 3.1/B1-A: neon-2-b1a-unsplit-heavy", "origin/bramcohen/neon-2-b1a-unsplit-heavy"),
        ("Heavy 3.1: neon-1-Sweep16Ready2752", "origin/bramcohen/neon-1-Sweep16Ready2752"),
        ("Heavy 3.1: neon-1-Sweep32Ready2752", "origin/bramcohen/neon-1-Sweep32Ready2752"),
        ("Heavy 3.1: neon-1-Sweep64Ready2752", "origin/bramcohen/neon-1-Sweep64Ready2752"),
        ("Heavy 3.1: neon-1-PriceEight/Peak/Bracket", "origin/bramcohen/neon-1-PriceEightReady2752"),
        ("Heavy 3.2+3.3: neon-1-heavy-s1b (L1/L1b + q=30)", "origin/bramcohen/neon-1-heavy-s1b"),
        ("Heavy 3.4: neon-1-heavy-finaldate (all 408 cells)", "origin/bramcohen/neon-1-heavy-finaldate"),
        ("Low 6.1: astra-w23-m1-retain + neon-2-low-rows-terminal", "origin/bramcohen/neon-2-low-rows-terminal"),
        ("Low 6.2: astra-w23-m1-joint (Ledgers/Fixed)", "origin/bramcohen/astra-w23-m1-joint"),
        ("Low 6.2: neon-1-joint-prefix (6.2.2.10-11)", "origin/bramcohen/neon-1-joint-prefix"),
        ("Low 6.3: neon-3-latefast-c43 (C4+.1-3 DP + Direct)", "origin/bramcohen/neon-3-latefast-c43"),
        ("Low 6.3: neon-3-LateFastEndDP (FastEnd book8)", "origin/bramcohen/neon-3-LateFastEndDP"),
        ("W12 Cert 7.7: w12-cap-walk + w12-cap-reserve", "origin/bramcohen/w12-cap-walk"),
        ("W12 Cert 7.7b: w12-cap-reserve", "origin/bramcohen/w12-cap-reserve"),
        ("W12 Cert 7.8: w12-cap-rate", "origin/bramcohen/w12-cap-rate"),
        ("W12 Cert 7.7c: w12-cap-joint", "origin/bramcohen/w12-cap-joint"),
    ]

    # Also include all Ready2752 branches!
    ready_refs = [
        r.strip()
        for r in git("for-each-ref", "--format=%(refname:short)", "refs/remotes/origin/bramcohen/*Ready2752*").splitlines()
        if r.strip()
    ]

    print("\n3. INCREMENTAL DEDUPLICATED SUPPLIER CLOSURES ADDED ON TOP OF int3-signer:")
    for label, ref in suppliers:
        smap = tree_src_map(ref)
        _, touched = diff_added_modified_mods(base_rev, ref)
        cl = closure_on_map(smap, touched, reader)
        new_mods = [m for m in cl if m not in union_mods]
        mod_deltas = sum(cl[m][1] - union_mods[m][1] for m in cl if m in union_mods and cl[m][0] != union_mods[m][0])
        new_bytes = sum(cl[m][1] for m in new_mods)
        for m in new_mods:
            union_mods[m] = (cl[m][0], cl[m][1])
        for m in cl:
            if cl[m][1] > union_mods[m][1]:
                pass
        print(f"   {label:56s}: +{len(new_mods):4d} new mods (+{new_bytes:10,d} B) | modified delta {mod_deltas:+8,d} B | touched={len(touched)}")

    ready_new = 0
    ready_bytes = 0
    for ref in sorted(ready_refs):
        smap = tree_src_map(ref)
        _, touched = diff_added_modified_mods(base_rev, ref)
        cl = closure_on_map(smap, touched, reader)
        for m in cl:
            if m not in union_mods:
                union_mods[m] = (cl[m][0], cl[m][1])
                ready_new += 1
                ready_bytes += cl[m][1]
    print(f"   All {len(ready_refs)} *Ready2752 probe branches (deduplicated)        : +{ready_new:4d} new mods (+{ready_bytes:10,d} B)")
    print(f"   ==> DEDUPLICATED EXISTING GIT UNION: {len(union_mods):,d} modules | {sum(v[1] for v in union_mods.values()):,d} B ({sum(v[1] for v in union_mods.values())/1048576:.3f} MiB)")

    # 4. Check SwapInventory2752 / ShrinkExcluded2752 (2ca184d204 and 315d20a4c3) against base_cl & union_mods!
    print("\n4. CHECKING ShrinkExcluded / SwapInventory2752 (2ca184d204 & 315d20a4c3) OVERLAP WITH int3-signer:")
    swap_map = tree_src_map("2ca184d204")
    shrink_map = tree_src_map("315d20a4c3")
    # Measure exact closure of SignLogCompleteAssembly2752 if we overlay 2ca184d204's changed modules (excluding RankCert S01 & CachedRows S11 to check overlap!)
    _, swap_touched = diff_added_modified_mods("d567274d44", "2ca184d204")
    already_same = sum(1 for m in swap_touched if m in base_map and base_map[m] == swap_map.get(m))
    print(f"   2ca184d204 touched {len(swap_touched)} modules vs d567274d44; already identical in int3-signer: {already_same}")
    overlay_all = dict(base_map)
    for m in swap_touched:
        if m in swap_map:
            overlay_all[m] = swap_map[m]
    cl_swap_all = closure_on_map(overlay_all, ["SignLogCompleteAssembly2752"], reader)
    print(f"   int3-signer with ALL 2ca184d204 swaps: {len(cl_swap_all):,d} mods ({len(cl_swap_all)-len(base_cl):+d}), {sum(v[1] for v in cl_swap_all.values()):,d} B ({sum(v[1] for v in cl_swap_all.values()) - sum(v[1] for v in base_cl.values()):+,d} B)")

    # Without S11 (CachedRows, to avoid double-counting B6-2) and S01 (RankCertK, to avoid double-counting C8) and S07/S12 (Load15/17, to avoid double-counting C2):
    overlay_disjoint = dict(base_map)
    for m in swap_touched:
        if any(k in m for k in ("CachedRows", "ShrinkCache", "RankCert", "Load15", "Load17")):
            continue
        if m in swap_map:
            overlay_disjoint[m] = swap_map[m]
    cl_swap_disj = closure_on_map(overlay_disjoint, ["SignLogCompleteAssembly2752"], reader)
    print(f"   int3-signer with 2ca184d204 swaps DISJOINT from B6-2/C8/C2: {len(cl_swap_disj):,d} mods ({len(cl_swap_disj)-len(base_cl):+d}), {sum(v[1] for v in cl_swap_disj.values()):,d} B ({sum(v[1] for v in cl_swap_disj.values()) - sum(v[1] for v in base_cl.values()):+,d} B)")

    # Also check 315d20a4c3 (astra-w23-shrink) swaps on top!
    _, shrink_touched = diff_added_modified_mods("cae8a714ff", "315d20a4c3")
    print(f"   315d20a4c3 touched {len(shrink_touched)} modules vs cae8a714ff; already identical in int3-signer: {sum(1 for m in shrink_touched if m in base_map and base_map[m] == shrink_map.get(m))}")

    # 5. Measure astra-w21-minsyntax (ee5ab7ecc4 vs ee5ab7ecc4~1) EXACTLY!
    print("\n5. EXACT MEASURED astra-w21-minsyntax (ee5ab7ecc4 vs ee5ab7ecc4~1):")
    min_map = tree_src_map("ee5ab7ecc4")
    pre_map = tree_src_map("ee5ab7ecc4~1")
    # Check lakefile globs on ee5ab7ecc4 to see exact surviving module set!
    min_lake = git("show", "ee5ab7ecc4:lakefile.toml")
    min_globs = set(re.findall(r'"([A-Za-z0-9_.]+)"', min_lake.split("globs = [", 1)[1]))
    print(f"   ee5ab7ecc4 lakefile globs: {len(min_globs):,d} surviving modules (vs {len(pre_map):,d} in ee5ab7ecc4~1 src/)")

    # Compare surviving modules that exist in pre_map and min_map, AND check what closure roots ee5ab7ecc4 kept!
    by_fam_surv = defaultdict(lambda: [0, 0, 0])  # [count, pre_bytes, min_bytes]
    for m in min_globs:
        if m in pre_map and m in min_map:
            sz_pre, _ = reader.info(pre_map[m])
            sz_min, _ = reader.info(min_map[m])
            f = classify_family(m)
            by_fam_surv[f][0] += 1
            by_fam_surv[f][1] += sz_pre
            by_fam_surv[f][2] += sz_min
    tot_c = sum(v[0] for v in by_fam_surv.values())
    tot_pre = sum(v[1] for v in by_fam_surv.values())
    tot_min = sum(v[2] for v in by_fam_surv.values())
    print(f"   Across {tot_c:,d} surviving minsyntax modules: {tot_pre:,d} B -> {tot_min:,d} B ({tot_min - tot_pre:+,d} B, {(1 - tot_min/tot_pre)*100:.2f}% reduction on surviving modules!)")
    for f in sorted(by_fam_surv):
        c, bp, bm = by_fam_surv[f]
        pct = (1 - bm / bp) * 100 if bp else 0
        print(f"     {f:26s}: {c:5d} mods | {bp:11,d} -> {bm:11,d} B (-{pct:5.2f}%)")

    # Also compare closure of SecurityClose2752 + SecurityBands2752 on ee5ab7ecc4~1 vs ee5ab7ecc4!
    for rname in ["SecurityClose2752", "SecurityBands2752", "Uniform2752SecurityInputs", "VerifierLimits2752"]:
        if rname in min_globs:
            c1 = closure_on_map(pre_map, [rname], reader)
            c2 = {m: v for m, v in closure_on_map(min_map, [rname], reader).items() if m in min_globs or m.startswith("ShrincsGolf")}
            b1 = sum(v[1] for v in c1.values())
            b2 = sum(v[1] for v in c2.values())
            print(f"   Root {rname:26s}: pre {len(c1):5d} mods ({b1:11,d} B) -> min {len(c2):5d} mods ({b2:11,d} B) = -{(1 - b2/b1)*100:.2f}% total!")

    reader.close()


if __name__ == "__main__":
    main()
