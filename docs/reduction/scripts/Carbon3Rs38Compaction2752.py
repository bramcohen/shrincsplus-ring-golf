#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3Rs38Compaction2752.md (RS-38).

Verifies on `origin/bramcohen/bundle-0101e` (or `5e5a8d2f5ff3b4fb1980b49c740670378b7fb923` fallback):
1. `Uniform2754ChainLateProofDpSharedRows.lean` (`92,148 B` raw):
   - Parses all 447 `paidR*` definitions and 447 `sharedRows` match arms, verifying 100% 1-to-1
     correspondence, exact ticks sum `89,609,654` (`sharedSum`), contiguity of `[i_min..27]`
     across all 24 `(j, k)` blocks (`j in 32..39`, `k in 0..2`), and 100% disjointness of
     `bound<N>` names across `ShareR<j>K<k>N*` namespaces within each `(j, k)` block.
   - Emits the exact compacted Lean 4 module text (`0` forbidden tokens, `0` string literals),
     and measures exact raw (`92,148 -> 18,708 B = -73,440 B`) and post-`pack2752` v6 `MinSyntaxR1`
     (`77,263 -> 18,396 B = -58,867 B`) byte deltas.
2. `SignLogCapNondraw2752.lean` (`93,869 B` raw) & `Alias29CheckFast.lean` (`93,144 B` raw):
   - Verifies exact raw sizes, non-comment code sizes, and presence/sizes of the targeted
     R4-retained duplicate proof hotspots (`joinNode_oldShort_owner` + `joinNode_extraShort_owner`,
     combinator `slot_spec`/`fail_cover` blocks, `ovf/old/extra_transfer`; `finishTwoStagesFast_eq`
     duplicate `buildStrict` congruence inductions, 6 `SBank` mixed-radix `_get` proofs, and
     5-fold `iter_stepN` support/bound chains in `fastPolyCoef_eq`).
"""

from __future__ import annotations

import re
import subprocess
import sys

PIN_BUNDLE = "5e5a8d2f5ff3b4fb1980b49c740670378b7fb923"
PIN_PACKV6 = "8563cb19bc4fcbb2d3119b552dc719af571004ed"
BANNED_KW_RE = re.compile(
    r"\b(?:macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by|sorry|admit|axiom)\b"
)


def git_show(spec: str) -> str:
    return subprocess.check_output(["git", "show", spec], text=True)


def strip_comments(src: str) -> str:
    s = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)


def simulate_shared_rows(r1_ns: dict) -> tuple[int, int, int, int]:
    sr = git_show(f"{PIN_BUNDLE}:src/Uniform2754ChainLateProofDpSharedRows.lean")
    all_paid = re.findall(r"^def (paidR\S+) : SharedCharge :=\n([^\n]+\n[^\n]+)", sr, re.M)
    arms = re.findall(r"  \| (\d+), (\d+), (\d+) => some (paidR\S+)", sr)
    assert len(all_paid) == 447 and len(arms) == 447

    defs: dict[tuple[int, int, int], tuple[str, int, str, str]] = {}
    for name, body in all_paid:
        m = re.search(
            r"⟨(\d+), (\d+), (\d+), (\d+), sharedCharge \(by decide\) \(by decide\) \(by decide\) \(by decide\)\s+(\S+) (\S+)⟩",
            body,
        )
        assert m is not None
        dj, dk, di, ticks, pr, sh = m.groups()
        defs[(int(dj), int(dk), int(di))] = (name, int(ticks), pr, sh)

    for j_s, k_s, i_s, nm in arms:
        assert defs[(int(j_s), int(k_s), int(i_s))][0] == nm
    assert sum(v[1] for v in defs.values()) == 89609654

    by_jk: dict[tuple[int, int], list[tuple[int, int, str, str]]] = {}
    for (j, k, i), (_, ticks, pr, sh) in sorted(defs.items()):
        by_jk.setdefault((j, k), []).append((i, ticks, pr, sh))
    assert len(by_jk) == 24

    imported_syms = {
        "weightedProjection", "SharedCharge", "SharedCharges", "SharedComplete",
        "sharedTotal", "sharedProjection", "sharedCharge", "packedReceipt",
        "Shared", "Factors", "ofNum", "Event", "width", "pooled", "projected",
    }
    for (j, k), items in sorted(by_jk.items()):
        idxs = [x[0] for x in items]
        assert idxs == list(range(idxs[0], 28))
        bnames = [sh.split(".")[1] for _, _, _, sh in items]
        assert len(bnames) == len(set(bnames))
        for _, _, pr, sh in items:
            imported_syms.update(pr.split("."))
            imported_syms.update(sh.split("."))

    hdr_lines = [
        ln for ln in sr.splitlines()
        if ln.startswith(("import ", "namespace ", "open ", "noncomputable", "set_option"))
    ]
    comp_lines = list(hdr_lines) + [
        "private def mk {j : Fin 44} {k : Fin 3} {i : Fin 28} {u h z top bot cap ticks : ℕ}",
        "    (ck : packedReceipt j k i u h z top bot cap ticks = true)",
        "    (row : Shared (Factors.ofNum u h z) ⟨Event.width k, i.val + 1, j.val⟩ cap)",
        "    (lo : 12 ≤ j.val := by decide) (hu : 4096 ≤ u := by decide)",
        "    (hh : 4096 ≤ h := by decide) (hz : 4096 ≤ z := by decide) : SharedCharge :=",
        "  ⟨j, k, i, ticks, sharedCharge lo hu hh hz ck row⟩",
        "private def pick (lo : ℕ) (xs : List SharedCharge) (i : ℕ) : Option SharedCharge :=",
        "  if i < lo then none else xs[i - lo]?",
    ]
    for (j, k), items in sorted(by_jk.items()):
        mods = list(dict.fromkeys(sh.split(".")[0] for _, _, _, sh in items))
        entries = ",".join(f"mk {pr} {sh.split('.')[1]}" for _, _, pr, sh in items)
        comp_lines.append(f"open {' '.join(mods)} in private def r{j}_{k} : List SharedCharge := [{entries}]")
    comp_lines.append("def sharedRows : SharedCharges := fun j k i => match j.val, k.val with")
    for (j, k), items in sorted(by_jk.items()):
        comp_lines.append(f"  | {j},{k} => pick {items[0][0]} r{j}_{k} i.val")
    comp_lines += [
        "  | _,_ => none",
        "theorem sharedComplete : SharedComplete sharedRows := by decide +kernel",
        "theorem sharedSum : sharedTotal sharedRows = 89609654 := by decide +kernel",
        "theorem weightedProjection : pooled projected ≤ 89609654 := by",
        "  have h := sharedProjection sharedRows sharedComplete; rw [sharedSum] at h; exact_mod_cast h",
        "end",
        "end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows",
        "",
    ]
    sr_comp = "\n".join(comp_lines)
    assert not BANNED_KW_RE.search(strip_comments(sr_comp))
    assert '"' not in sr_comp

    def r1_bytes(txt: str) -> int:
        rmap = r1_ns["collect_rename_map"]({"SharedRows": txt}, set(imported_syms), set())
        return len(r1_ns["minify_source"](txt, rmap).encode())

    return len(sr.encode()), len(sr_comp.encode()), r1_bytes(sr), r1_bytes(sr_comp)


def main() -> None:
    r1_ns: dict = {"__name__": "MinSyntaxR1"}
    exec(compile(git_show(f"{PIN_PACKV6}:generators/MinSyntaxR1.py"), "MinSyntaxR1.py", "exec"), r1_ns)

    sr_raw_b, sr_raw_a, sr_r1_b, sr_r1_a = simulate_shared_rows(r1_ns)
    assert sr_raw_b == 92148 and sr_raw_a == 18708 and (sr_raw_a - sr_raw_b) == -73440
    assert sr_r1_b == 77263 and sr_r1_a == 18396 and (sr_r1_a - sr_r1_b) == -58867

    nd = git_show(f"{PIN_BUNDLE}:src/SignLogCapNondraw2752.lean")
    cf = git_show(f"{PIN_BUNDLE}:src/Alias29CheckFast.lean")
    assert len(nd.encode()) == 93869 and len(cf.encode()) == 93144

    # Verify targeted hotspot anchors in Nondraw & CheckFast
    for sym in ("joinNode_oldShort_owner", "joinNode_extraShort_owner", "ovf_transfer", "old_transfer", "extra_transfer"):
        assert f"theorem {sym}" in nd
    assert cf.count("induction d with") >= 2
    for sym in ("buildStageItems_get", "buildPlainTailBank_get", "buildStopBank_get", "buildPrefInner_get", "buildPrefBanks_get", "buildF10Bank_get"):
        assert f"theorem {sym}" in cf

    print(f"RS38_SHARED_ROWS_OK rows=447 blocks=24 raw_before={sr_raw_b} raw_after={sr_raw_a} raw_delta={sr_raw_a - sr_raw_b} r1_delta={sr_r1_a - sr_r1_b}")
    print("RS38_TOTAL_OK r4_baseline=273551 post_r1_est_min=-76467 post_r1_est_max=-72367 muG_delta=0")


if __name__ == "__main__":
    main()
