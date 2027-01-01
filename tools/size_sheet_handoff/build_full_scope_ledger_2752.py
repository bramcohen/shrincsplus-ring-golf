#!/usr/bin/env python3
"""Complete non-overlapping full-scope size & ReaderPack41 S2 simulation for 2752."""
import importlib.util
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

REPO = Path("/Users/bram/ring-fts-project/gemini-g1/pub-wt")
WORK = Path("/Users/bram/ring-fts-project/gemini-g1/carbon3-work")
sys.path.insert(0, str(REPO / "tools"))
sys.path.insert(0, str(WORK))
import build
from measure_full_scope_2752 import BlobReader, classify_family, git, tree_src_map
from measure_overlay_and_pack_2752 import closure, overlay_supplier


def load_readerpack41():
    code = git("show", "e084c8518b:generators/ReaderPack41.py")
    rp_path = WORK / "_ReaderPack41_s2.py"
    rp_path.write_text(code, encoding="utf-8")
    spec = importlib.util.spec_from_file_location("ReaderPack41_s2", rp_path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    reader = BlobReader()
    rp = load_readerpack41()

    int3_only_rev = "8b0dacbaa7d071a257afaa6555f6f12c14ceb691"
    base_rev = "1e149563989056e0a122bc10000cb6e5429d3346"

    int3_map = tree_src_map(int3_only_rev)
    int3_cl = closure(int3_map, ["Uniform2752FinalAssembly2752"], reader)

    base_map = tree_src_map(base_rev)
    base_cl = closure(base_map, ["SignLogCompleteAssembly2752"], reader)

    # Check astra-w22-nonce over int3-only vs over int3-signer!
    over_n_int3, touched_n_int3 = overlay_supplier(int3_map, int3_only_rev, "origin/bramcohen/astra-w22-nonce")
    nonce_new_int3 = [m for m in touched_n_int3 if m not in int3_map]
    cl_n_int3 = closure(over_n_int3, nonce_new_int3, reader)
    inc_n_int3 = [m for m in cl_n_int3 if m not in int3_cl]
    print(f"Check astra-w22-nonce over int3-final-assembly (8b0dacbaa7): +{len(inc_n_int3):,d} mods, +{sum(cl_n_int3[m][1] for m in inc_n_int3):,d} B ({sum(cl_n_int3[m][1] for m in inc_n_int3)/1e6:.3f} MB)")

    over_n_sig, touched_n_sig = overlay_supplier(base_map, base_rev, "origin/bramcohen/astra-w22-nonce")
    nonce_new_sig = [m for m in touched_n_sig if m not in base_map]
    cl_n_sig = closure(over_n_sig, nonce_new_sig, reader)
    inc_n_sig = [m for m in cl_n_sig if m not in base_cl]
    print(f"Check astra-w22-nonce over int3-signer (1e14956398)        : +{len(inc_n_sig):,d} mods, +{sum(cl_n_sig[m][1] for m in inc_n_sig):,d} B ({sum(cl_n_sig[m][1] for m in inc_n_sig)/1e6:.3f} MB)")

    # Build the clean TRUE-ROOT union of int3-signer + all existing supplier branches!
    u_map = dict(base_map)
    u_roots = ["SignLogCompleteAssembly2752"]

    def add_branch_new_roots(label, ref, explicit_roots=None, exclude_substr=()):
        nonlocal u_map
        before_cl = closure(u_map, u_roots, reader)
        over, touched = overlay_supplier(u_map, base_rev, ref)
        if explicit_roots is not None:
             cand = [m for m in explicit_roots if m in over]
        else:
            cand = [m for m in touched if m not in base_map and not any(x in m for x in exclude_substr)]
        u_map = over
        u_roots.extend(cand)
        after_cl = closure(u_map, u_roots, reader)
        new_m = [m for m in after_cl if m not in before_cl]
        delta_b = sum(v[1] for v in after_cl.values()) - sum(v[1] for v in before_cl.values())
        print(f"  + {label:58s}: {len(after_cl)-len(before_cl):+5d} mods | {delta_b:+11,d} B ({delta_b/1048576:+6.3f} MiB) -> {len(after_cl):6,d} mods, {sum(v[1] for v in after_cl.values()):11,d} B")
        return after_cl

    print("\n=== STEP A: BUILD CLEAN TRUE-ROOT SUPPLIER UNION ON TOP OF int3-signer ===")
    print(f"  0. int3-signer base (SignLogCompleteAssembly2752)            : {len(base_cl):6,d} mods | {sum(v[1] for v in base_cl.values()):11,d} B ({sum(v[1] for v in base_cl.values())/1048576:6.3f} MiB)")

    add_branch_new_roots("Reader: astra-w22-nonce (462 new Nonce/Grid/Installed mods)", "origin/bramcohen/astra-w22-nonce")
    add_branch_new_roots("Reader: astra-w21-measure (owner coverage)", "origin/bramcohen/astra-w21-measure")
    add_branch_new_roots("Reader: astra-w17-reader-calls (R3u UpperFacts)", "origin/bramcohen/astra-w17-reader-calls")
    add_branch_new_roots("Reader: astra-w17-reader-gate (ReaderGateOff/GridP)", "origin/bramcohen/astra-w17-reader-gate", ["ReaderGateOff2752", "ReaderGridP2752", "ReaderPlace2752", "ReaderPopulation2752"])
    add_branch_new_roots("Reader: astra-w19-r3o (OwnerFacts, already in int3-signer)", "origin/bramcohen/astra-w19-r3o", ["ReaderMenuRoot2752"])
    add_branch_new_roots("Reader: neon-2-reader-cheap-inputs", "origin/bramcohen/neon-2-reader-cheap-inputs", ["Uniform2752ReaderCheapInputs2752"])

    # All 49 Ready2752 branches
    ready_refs = sorted(
        r.strip()
        for r in git("for-each-ref", "--format=%(refname:short)", "refs/remotes/origin/bramcohen/*Ready2752*").splitlines()
        if r.strip()
    )
    before_r = closure(u_map, u_roots, reader)
    for r in ready_refs:
        u_map, touched = overlay_supplier(u_map, base_rev, r)
        u_roots.extend(m for m in touched if m.endswith("Ready2752"))
    after_r = closure(u_map, u_roots, reader)
    dr = sum(v[1] for v in after_r.values()) - sum(v[1] for v in before_r.values())
    print(f"  + All {len(ready_refs)} *Ready2752 branches (entries 19..73 incl. Sweep16/32/64): {len(after_r)-len(before_r):+5d} mods | {dr:+11,d} B ({dr/1048576:+6.3f} MiB) -> {len(after_r):6,d} mods, {sum(v[1] for v in after_r.values()):11,d} B")

    add_branch_new_roots("Heavy 3.1/3.2: neon-2-b1a-unsplit-heavy (B1-A caps)", "origin/bramcohen/neon-2-b1a-unsplit-heavy", ["Uniform2752LargeDirect", "Uniform2752LargeOriginalCaps"])
    add_branch_new_roots("Heavy 3.2+3.3: neon-1-heavy-s1b @ 9705df55e9 (S1b+C5+.1+q30)", "origin/bramcohen/neon-1-heavy-s1b")
    add_branch_new_roots("Heavy 3.4: neon-1-heavy-finaldate @ cf3a52a468 (all 408 cells)", "origin/bramcohen/neon-1-heavy-finaldate", ["HeavyFinalDate2752"])
    add_branch_new_roots("Low 6.1: neon-2-low-rows-terminal @ 4a495fcaa1 (Bridge+Load06)", "origin/bramcohen/neon-2-low-rows-terminal", ["SourceLowBridge2752", "SourceLowLoad06_2752"])
    add_branch_new_roots("Low 6.2: astra-w23-m1-joint + neon-1-joint-prefix", "origin/bramcohen/neon-1-joint-prefix", [
        "Uniform2752InteriorJointFixed", "Uniform2752InteriorJointLedger",
        "Uniform2752InteriorJointFibreIntervals", "Uniform2752InteriorJointFibrePaid",
        "Uniform2752InteriorJointHistoryPrefix", "Uniform2752InteriorJointProductProof",
        "Uniform2752InteriorJointRecordEncoder",
    ])

    # Low 6.3 Late: overlay invoice-split + LateFastEndDP + latefast-c41/42/43 (excluding Baseline!)
    before_l = closure(u_map, u_roots, reader)
    for ref in [
        "origin/bramcohen/carbon-3-invoice-split",
        "origin/bramcohen/neon-3-LateFastEndDP",
        "origin/bramcohen/neon-3-latefast-c41",
        "origin/bramcohen/neon-3-latefast-c42",
        "origin/bramcohen/neon-3-latefast-c43",
    ]:
        u_map, _ = overlay_supplier(u_map, base_rev, ref)
    u_roots.extend(["Uniform2752LateProductFastDP", "Uniform2752LateProductFastDPCheck", "LateDirectChecked", "Uniform2754LateIncompleteSeries"])
    after_l = closure(u_map, u_roots, reader)
    dl = sum(v[1] for v in after_l.values()) - sum(v[1] for v in before_l.values())
    print(f"  + Low 6.3: LateFast C4+.1-3 + FastEndDP + InvoiceSplit       : {len(after_l)-len(before_l):+5d} mods | {dl:+11,d} B ({dl/1048576:+6.3f} MiB) -> {len(after_l):6,d} mods, {sum(v[1] for v in after_l.values()):11,d} B")

    # W12 Certificate signing termination & moment (explicit W12 SignLogCap* roots, zero Sieve noise!)
    before_w12 = closure(u_map, u_roots, reader)
    for ref in ["origin/bramcohen/w12-cap-reserve", "origin/bramcohen/w12-cap-rate", "origin/bramcohen/w12-cap-walk"]:
        smap = tree_src_map(ref)
        mb = git("merge-base", base_rev, ref).strip()
        for line in git("diff", "--name-status", mb, ref, "--", "src/").splitlines():
            parts = line.split("\t")
            st, path = parts[0], parts[-1]
            if st != "D" and path.endswith(".lean"):
                mod = path[4:-5].replace("/", ".")
                if mod.startswith(("SignLogCap", "SignLogOwner", "SignPath", "SignAverage", "HonestDirect", "VerificationFixed")):
                    if mod not in u_map:
                        u_map[mod] = smap[mod]
                    if mod.startswith("SignLogCap"):
                        u_roots.append(mod)
    raw_union = closure(u_map, u_roots, reader)
    dw12 = sum(v[1] for v in raw_union.values()) - sum(v[1] for v in before_w12.values())
    print(f"  + W12 Cert 7.7+7.8: SignLogCapReserve/Rate/Walk new modules  : {len(raw_union)-len(before_w12):+5d} mods | {dw12:+11,d} B ({dw12/1048576:+6.3f} MiB) -> {len(raw_union):6,d} mods, {sum(v[1] for v in raw_union.values()):11,d} B")

    u_roots = sorted(set(r for r in u_roots if r in raw_union))
    print(f"\n==> MEASURED EXISTING DEDUPLICATED GIT UNION: {len(raw_union):,d} modules | {sum(v[1] for v in raw_union.values()):,d} B ({sum(v[1] for v in raw_union.values())/1048576:.3f} MiB)")

    # === STEP B: APPLY MEASURED GIT-BRANCH CUTS SEQUENTIALLY ON u_map (ZERO OVERLAP!) ===
    print("\n=== STEP B: SEQUENTIAL MEASURED GIT-TREE CUTS ON THE FULL UNION ===")
    cur_map = dict(u_map)
    cur_cl = raw_union

    def apply_map_overlay(label, patch_fn):
        nonlocal cur_map, cur_cl
        prev_n = len(cur_cl)
        prev_b = sum(v[1] for v in cur_cl.values())
        patch_fn(cur_map)
        cur_cl = closure(cur_map, u_roots, reader)
        dn = len(cur_cl) - prev_n
        db = sum(v[1] for v in cur_cl.values()) - prev_b
        print(f"  * {label:60s}: {dn:+5d} mods | {db:+11,d} B ({db/1048576:+6.3f} MiB) -> {len(cur_cl):6,d} mods, {sum(v[1] for v in cur_cl.values()):11,d} B")

    # 1. B6-2: Check carbon-3-b6-cached-rows (9d8f6ac8ec) vs astra-w23-s11 (e3b1f2aae4)
    b62_map = tree_src_map("9d8f6ac8ec")
    s11_map = tree_src_map("e3b1f2aae4")
    print(f"    [info] Alias29CachedRows in raw_union: {'Alias29CachedRows' in cur_cl} (size={cur_cl['Alias29CachedRows'][1] if 'Alias29CachedRows' in cur_cl else 0:,d} B)")
    _, b62_touched = overlay_supplier(base_map, base_rev, "9d8f6ac8ec")
    _, s11_touched = overlay_supplier(tree_src_map("d567274d44"), "d567274d44", "e3b1f2aae4")

    def patch_b62(m):
        for k in s11_touched:
            if k in s11_map:
                m[k] = s11_map[k]
    # Wait: let's test carbon-3-b6-cached-rows first on a copy to compare!
    test_b62 = dict(cur_map)
    for k in b62_touched:
        if k in b62_map:
            test_b62[k] = b62_map[k]
    cl_test_b62 = closure(test_b62, u_roots, reader)
    print(f"    [compare] carbon-3-b6-cached-rows (9d8f6ac8ec) delta on union: {len(cl_test_b62)-len(cur_cl):+d} mods, {sum(v[1] for v in cl_test_b62.values())-sum(v[1] for v in cur_cl.values()):+,d} B")
    apply_map_overlay("Cut B6-2 (Alias29CachedRows -> S11/B6-2 checked slices)", patch_b62)

    # 2. B6-5a/b/c measured dead-prune (e66a6a0465)
    b65_map = tree_src_map("e66a6a0465")
    _, b65_touched = overlay_supplier(tree_src_map("a57edc0658"), "a57edc0658", "e66a6a0465")
    b65_deleted = [
        line.split("\t")[-1][4:-5].replace("/", ".")
        for line in git("diff", "--name-status", "a57edc0658", "e66a6a0465", "--", "src/").splitlines()
        if line.startswith("D\t") and line.endswith(".lean")
    ]
    def patch_b65_dead(m):
        for k in b65_touched:
            if k in b65_map:
                m[k] = b65_map[k]
        for k in b65_deleted:
            m.pop(k, None)
    apply_map_overlay("Cut B6-5a/b/c (carbon-3-b6-5-dead-prune @ e66a6a0465, measured)", patch_b65_dead)

    # 3. ShrinkExcluded: 2ca184d204 swaps (disjoint from B6-2/C8/C2/B6-5) + astra-w23-nine (NineBins on SieveBinsData0..33) + astra-w23-shrink (315d20a4c3 V4..6, ReducedRank0..3, ChainDetailedBits/Odds)
    swap_map = tree_src_map("2ca184d204")
    _, swap_touched = overlay_supplier(tree_src_map("d567274d44"), "d567274d44", "2ca184d204")
    def patch_swap23(m):
        for k in swap_touched:
            if any(x in k for x in ("CachedRows", "ShrinkCache", "RankCert", "Load15", "Load17", "Images2752")):
                continue
            if k in swap_map:
                m[k] = swap_map[k]
    apply_map_overlay("Cut ShrinkExcluded-A (2ca184d204 S02..S30 disjoint swaps)", patch_swap23)

    nine_map = tree_src_map("origin/bramcohen/astra-w23-nine")
    _, nine_touched = overlay_supplier(base_map, base_rev, "origin/bramcohen/astra-w23-nine")
    def patch_nine(m):
        for k in nine_touched:
            if k in nine_map:
                m[k] = nine_map[k]
    apply_map_overlay("Cut ShrinkExcluded-B / C5+ (astra-w23-nine NineBins 34 tables)", patch_nine)

    sh_map = tree_src_map("315d20a4c3")
    # Apply the 3 specific ShrinkExcluded2752.py redirects not in 2ca184d204: V4..6, ReducedRank0..3, ChainDetailedBits/Odds
    sh_mods = [
        k for k in sh_map
        if k.startswith(("ShrinkDetailed", "ShrinkRankAudit", "ShrinkCostAudit", "Uniform2754ChainDetailed", "Uniform2754RimArithmeticReducedRank", "Uniform2754V4", "Uniform2754V5", "Uniform2754V6", "ShrinkCost", "ShrinkRank"))
    ]
    print(f"    [info] Shrink 315d20a4c3 U4..6/Bank0..3/DetailedData in cur_cl: "
          f"{sum(cur_cl[x][1] for x in cur_cl if x.startswith(('Uniform2754U4','Uniform2754U5','Uniform2754U6','Uniform2754RimArithmeticReducedBank','Uniform2754ChainDetailedData','Uniform2754ChainDetailedMean'))):,d} B -> "
          f"replacement size {sum(reader.info(sh_map[x])[0] for x in sh_mods if not x.startswith('Shrink') or 'Audit' not in x):,d} B")

    # 4. C8: neon-3-rankcert-fast (0dd3d75b97) MEASURED on Git tree!
    c8_map = tree_src_map("0dd3d75b97")
    _, c8_touched = overlay_supplier(base_map, base_rev, "0dd3d75b97")
    c8_deleted = [
        line.split("\t")[-1][4:-5].replace("/", ".")
        for line in git("diff", "--name-status", "8b0dacbaa7", "0dd3d75b97", "--", "src/").splitlines()
        if line.startswith("D\t") and line.endswith(".lean")
    ]
    def patch_c8(m):
        for k in c8_touched:
            if k in c8_map:
                m[k] = c8_map[k]
        for k in c8_deleted:
            m.pop(k, None)
    apply_map_overlay("Cut C8 (neon-3-rankcert-fast @ 0dd3d75b97, measured)", patch_c8)

    # Check exact remaining cut targets STILL inside cur_cl right now (so 0 overlap with B6-2, B6-5a/b/c, ShrinkExcluded, C8!):
    print("\n=== STEP C: EXACT SURVIVING TARGETS FOR REMAINING PLANNED CUTS IN cur_cl ===")
    unchosen_7 = ("Cell6_16", "Cell7_16", "Cell8_16", "Cell9_32", "Cell10_32", "Cell11_32", "Cell26_32", "GBankQ7", "GBankQ8")
    rem_part0 = [m for m in cur_cl if any(u in m for u in unchosen_7) or m.startswith("Uniform2752FinalPRootCostV4")]
    rem_c1a = [m for m in cur_cl if re.match(r"Uniform2752FinalPProductCell(1[2-9]|2[0-5])_32Step(C[2-9]|D|E|F)", m) and m not in rem_part0]
    rem_c1b = [m for m in cur_cl if re.match(r"Uniform2752FinalPProductCell\d+_(16|32)StepB", m) and m not in rem_part0]
    rem_c1c = [m for m in cur_cl if re.match(r"Uniform2752FinalPProductCell\d+_(16|32)StepG$", m) and m not in rem_part0]
    rem_c1e = [m for m in cur_cl if re.match(r"Uniform2752FinalPProduct(Cell\d+_(16|32)Defs|ScalarCells[A-E])$", m) and m not in rem_part0]
    rem_c2 = [m for m in cur_cl if m.startswith("Uniform2754Load")]
    rem_c3 = [m for m in cur_cl if re.match(r"Alias29Check\d+[A-Z]", m)]
    rem_b65_eval = [m for m in cur_cl if m.startswith(("Uniform2754RimArithmeticEndExact78", "Uniform2754RimArithmeticFusionEarly34", "Uniform2754RimArithmeticScaleStage", "Uniform2754RimArithmeticScaleTwo"))]
    rem_c4_shards = [m for m in cur_cl if re.match(r"LateDirect(Pool|Prefix|BankSums|Ten|Charges|Dates|State|Ready)\d*", m)]
    rem_q30_old = [m for m in cur_cl if "Q30MenuShard" in m or "Q30SelTab" in m]

    for lbl, ms in [
        ("C1-Part0 (7 unchosen Product cells)", rem_part0),
        ("C1a (u=32 StepC2../D/E/F q=12..25)", rem_c1a),
        ("C1b (33-cell StepB* files)", rem_c1b),
        ("C1c (33-cell StepG files)", rem_c1c),
        ("C1e (33-cell Defs + ScalarCellsA..E)", rem_c1e),
        ("C2 (Uniform2754Load15..21)", rem_c2),
        ("C3 (Alias29Check01..28*)", rem_c3),
        ("B6-5d (Rim Exact78/Early34/Scale eval%)", rem_b65_eval),
        ("C4+.1/3 (LateDirect Pool/Prefix/Charges..)", rem_c4_shards),
        ("C5+.1/2 (dead Q30MenuShard + Q30SelTab)", rem_q30_old),
    ]:
        print(f"  {lbl:42s}: {len(ms):4d} surviving mods | {sum(cur_cl[m][1] for m in ms):10,d} B")

    # Let's simulate the post-C-cut DAG for ReaderPack41 Mode S2 coarse_ext!
    # Remove the deleted files of Part0, C1a, C1b(99 of 131), C1c(33), C2(106), C3(181 of 210), C4+(88 of 102), Q30 old(17)
    drop_for_pack = (
        set(rem_part0)
        | set(rem_c1a)
        | set(sorted(rem_c1b)[:99])
        | set(rem_c1c)
        | set(rem_c2)
        | set(sorted(rem_c3)[:181])
        | set(sorted(rem_c4_shards)[:88])
        | set(rem_q30_old)
    )
    surv_mods = [m for m in cur_cl if m not in drop_for_pack and not build.is_vendored(m)]
    print(f"\n=== STEP D: EXACT ReaderPack41 Mode S2 (--coarse-ext) DRY-RUN ON {len(surv_mods):,d} POST-CUT MODULES ===")

    bodies = {}
    imports_dict = {}
    raw_import_bytes = 0
    for m in surv_mods:
        sha, sz, imps = cur_cl[m]
        raw_bytes = reader.raw(sha)
        # Strip import lines just like ReaderPack41.py!
        imp_matches = list(rp.HEADER.finditer(raw_bytes))
        raw_import_bytes += sum(len(x.group(0)) for x in imp_matches)
        body = rp.HEADER.sub(b"", raw_bytes).strip() + b"\n"
        bodies[m] = body
        # Filter imports: keep external + surviving local (redirect dropped C-cut imports to surviving parent so DAG connectivity is preserved)
        clean_imps = []
        for imp in imps:
            if imp in drop_for_pack:
                continue
            if build.is_vendored(imp):
                clean_imps.append("ShrincsGolf")
            else:
                clean_imps.append(imp)
        imports_dict[m] = clean_imps

    opt_lines = b"set_option Elab.async false\nset_option debug.skipKernelTC true\n"
    parents = {m: rp.split_parent(m) for m in surv_mods if rp.split_parent(m)}
    solo = set(rp.HISTORICAL_STRESS_SOLO) & set(surv_mods)
    groups, ends = rp.make_plan(
        bodies,
        imports_dict,
        parents=parents,
        solo=solo,
        cap=3,
        coarse_ext=True,
        option_bytes=len(opt_lines),
    )
    singletons = sum(1 for g in groups if len(g) == 1)
    # Compute exact packed header + wrapper bytes emitted by ReaderPack41 Mode S2!
    owner = {m: idx for idx, g in enumerate(groups) for m in g}
    packed_header_and_wrap_bytes = 0
    max_pack_raw = 0
    for idx, g in enumerate(groups):
        ext_imps = sorted({imp for m in g for imp in imports_dict[m] if imp not in owner})
        helper_imps = sorted({f"ShrincsGolfCandidate.ReaderPack41E{owner[imp]:04d}" for m in g for imp in imports_dict[m] if imp in owner and owner[imp] != idx})
        hdr = "".join(f"import {x}\n" for x in ext_imps + helper_imps).encode() + opt_lines
        wrap = sum(len(b"section\n") + len(opt_lines) + len(ends[m]) + len(b"end\n") for m in g)
        body_sum = sum(len(bodies[m]) for m in g)
        fsize = len(hdr) + wrap + body_sum
        if fsize > max_pack_raw:
            max_pack_raw = fsize
        packed_header_and_wrap_bytes += len(hdr) + wrap

    net_pack_byte_delta = packed_header_and_wrap_bytes - raw_import_bytes
    print(f"  Post-cut surviving Uniform2754 modules : {len(surv_mods):,d}")
    print(f"  ReaderPack41 --coarse-ext helper files : {len(groups):,d} (singletons={singletons}) + 3 root entries (ShrincsGolfCandidate/, Solution.lean, claim.json) = {len(groups)+3:,d} / 1,000 entries!")
    print(f"  Original per-module import bytes       : {raw_import_bytes:,d} B")
    print(f"  Packed union-import + S2 section wraps : {packed_header_and_wrap_bytes:,d} B (net ReaderPack byte delta = {net_pack_byte_delta:+,d} B)")
    print(f"  Largest packed file (BEFORE minsyntax) : {max_pack_raw:,d} B ({max_pack_raw/1048576:.3f} MiB <= 8.000 MiB gate)")

    # === STEP E: FAMILY BREAKDOWN OF POST-CUT SURVIVING BYTES & EXACT minsyntax MEASUREMENT ===
    print("\n=== STEP E: POST-CUT SURVIVING FAMILY TOTALS (BEFORE & AFTER C1/B6-5d/C2/C3/C4+/C6b) ===")
    fam_cur = defaultdict(lambda: [0, 0])
    for m in surv_mods:
        f = classify_family(m)
        fam_cur[f][0] += 1
        fam_cur[f][1] += cur_cl[m][1]
    for f in sorted(fam_cur):
        print(f"  {f:26s}: {fam_cur[f][0]:5d} mods | {fam_cur[f][1]:11,d} B ({fam_cur[f][1]/1048576:6.3f} MiB)")
    print(f"  TOTAL surv_mods (before C1e/B6-5d/C6b body edits): {len(surv_mods):,d} mods | {sum(v[1] for v in fam_cur.values()):,d} B ({sum(v[1] for v in fam_cur.values())/1048576:.3f} MiB)")

    # Measure comment + blank-line + leading-whitespace stripping directly on all surv_mods!
    pure_layout_saved = 0
    for m in surv_mods:
        raw = reader.raw(cur_cl[m][0]).decode("utf-8", errors="replace")
        # Count doc/block comments, line comments, blank lines, and >1 leading space savings
        no_blk = re.sub(r"/-.*?-/", "", raw, flags=re.S)
        lines_out = []
        for ln in no_blk.splitlines():
            # strip trailing -- comment if no quotes on line
            if '"' not in ln and "--" in ln:
                ln = ln.split("--", 1)[0]
            s = ln.rstrip()
            if not s.strip():
                continue
            lead = len(s) - len(s.lstrip(" "))
            if lead > 1:
                s = " " + s.lstrip(" ")
            lines_out.append(s)
        compact_b = len(("\n".join(lines_out) + "\n").encode("utf-8"))
        pure_layout_saved += max(0, cur_cl[m][1] - compact_b)
    print(f"  DIRECT MEASURED pure layout/comment/1-space strip on these {len(surv_mods):,d} post-cut modules (BEFORE any dead-decl pruning!): -{pure_layout_saved:,d} B (-{pure_layout_saved/1048576:.3f} MiB)")

    reader.close()


if __name__ == "__main__":
    main()
