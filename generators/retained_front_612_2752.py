#!/usr/bin/env python3
"""Reproduce and verify the generated certificate modules for RetainedFront612 (entry 49):
  - `src/Uniform2752RetainedFrontSplits.lean` (519 optimal 220-bit splits via `Alias29.Streams.decode`)
  - `src/Uniform2752RetainedFrontRates0..4.lean` (5 files x 4 rates = 20 rates across 38 `b = false` slots)
  - `src/RetainedFront612Ready2752.lean` (`Ready2752.RetainedFront612.checked` over all 612 cases)

Parses `src/Uniform2752RetainedDated.lean` and `src/Uniform2752RetainedArithmetic.lean` directly,
computes the greedy-minimal 220-bit splits from first principles (`RetainedTablesFront2752.py`),
round-trip verifies `Alias29.Streams.decode` + `unpackAll` in Python, and writes (`--write`) or
checks byte-for-byte identity (`--check`) of all 7 generated Lean modules.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "docs/reduction/scripts"))
sys.path.insert(0, str(REPO_ROOT / "generators"))

import RetainedFrontSieve2752 as RFS
import RetainedTablesFront2752 as RTF
import Uniform2754WorkerThreeEarlySieve as S
import image_streams_2752 as IS

ENDPOINTS = RTF.ENDPOINTS
RATES20 = RTF.RATES20


def compute_sieve_and_splits() -> tuple[
    list[tuple[int, int, int]],
    dict[tuple[int, int], int],
    list[list[list[tuple[int, int]]]],
]:
    """Return:
      - `slots38`: sorted list of 38 `(r, first, front_idx)` triples for `b = false`
      - `slot_of_ej`: dict `(e, j) -> s in 0..37` for all 324 `b = false` cases
      - `slot_splits`: 38 x 7 list of `Splits = list[(mask, cut)]` (total 519 splits)
    """
    dated_src = (REPO_ROOT / "src/Uniform2752RetainedDated.lean").read_text(encoding="utf-8")
    arith_src = (REPO_ROOT / "src/Uniform2752RetainedArithmetic.lean").read_text(encoding="utf-8")
    prices_by_e, lean_fronts, rate_fronts_by_e = RTF.parse_lean_dated_and_fronts(dated_src, arith_src)

    # 1. Main part
    main_h_all: dict[int, list[list[int]]] = {}
    for r in RATES20:
        out = RFS.partials(29, r)
        mh = [[0] * 21 for _ in range(8)]
        for i in range(30):
            part = out[i]
            assert sum(sum(row) for row in part) < (1 << 320)
            den = S.FAR * S.NEAR * (S.T ** i)
            st = min(i, S.CUT)
            for h in range(st, 8):
                for c in range(21):
                    val = part[h - st][c]
                    if val:
                        mh[h][c] += S.ceildiv(val, den)
        main_h_all[r] = mh

    # 2. Extra part
    menu_rows = S.menus(29)
    extra_sum_all: dict[int, list[list[int]]] = {}
    for r in RATES20:
        falling = [1]
        for j in range(6):
            falling.append(falling[-1] * max(0, r - j))
        raw_ex = [[[0] * 21 for _ in range(8)] for _ in range(6)]
        for (i, menu), cols in menu_rows:
            mx = [0] * (8 - i)
            for m, g, c in menu:
                tl = S.small(29, r, m, c, g, falling)
                if tl is not None:
                    for idx, v in enumerate(S.levels(i, tl)):
                        if v > mx[idx]:
                            mx[idx] = v
            for col, w in cols.items():
                for l_idx, v in enumerate(mx):
                    if v:
                        raw_ex[i][i + l_idx][col] += w * v
        es = [[0] * 21 for _ in range(8)]
        for i in range(6):
            den = S.FAR * S.NEAR * (S.T ** i)
            for h in range(i, 8):
                for c in range(21):
                    if raw_ex[i][h][c]:
                        es[h][c] += S.ceildiv(raw_ex[i][h][c], den)
        extra_sum_all[r] = es

    # 3. Map all 324 b = false (e, j) pairs to (r, first, front_idx)
    rf_to_fidx: dict[tuple[int, int], int] = {}
    ej_to_rf: dict[tuple[int, int], tuple[int, int]] = {}
    lane_mask = (1 << 225) - 1

    for e in ENDPOINTS:
        for j in range(36):
            r = RTF.first_rate_from_lean(prices_by_e, e, j, False)
            first = min(max(0, 5 - j), 2)
            fidx = RTF.front_idx_from_lean(rate_fronts_by_e, e, j, False)
            if (r, first) in rf_to_fidx:
                assert rf_to_fidx[(r, first)] == fidx
            else:
                rf_to_fidx[(r, first)] = fidx
            ej_to_rf[(e, j)] = (r, first)

    assert len(rf_to_fidx) == 38
    slots38 = [(r, first, rf_to_fidx[(r, first)]) for (r, first) in sorted(rf_to_fidx)]
    rf_to_slot = {(r, first): s for s, (r, first, _) in enumerate(slots38)}
    slot_of_ej = {ej: rf_to_slot[rf] for ej, rf in ej_to_rf.items()}

    # 4. Compute optimal greedy 220-bit splits for each of the 38 x 7 = 266 entries
    slot_splits: list[list[list[tuple[int, int]]]] = []
    total_splits = 0
    for r, first, fidx in slots38:
        mh = main_h_all[r]
        es = extra_sum_all[r]
        front_w = lean_fronts[fidx]
        per_z: list[list[tuple[int, int]]] = []
        for z in range(7):
            M = [sum(mh[h][7 * f + z] for f in range(first, 3)) for h in range(8)]
            E = [sum(es[h][7 * f + z] for f in range(first, 3)) for h in range(8)]
            target = (front_w >> (225 * z)) & lane_mask
            assert target == max(M[h] + E[h] for h in range(8))
            todo = set(range(8))
            cuts: list[tuple[int, int]] = []
            while todo:
                pivot = min(todo, key=lambda h: (target - E[h], h))
                cut = target - E[pivot]
                assert 0 <= cut < (1 << 216)
                keep = {h for h in todo if M[h] <= cut}
                assert pivot in keep and all(cut + E[h] <= target for h in keep)
                mask = sum(1 << h for h in keep)
                assert 1 <= mask < 256
                cuts.append((mask, cut))
                todo -= keep
            assert 1 <= len(cuts) <= 4
            per_z.append(cuts)
            total_splits += len(cuts)
        slot_splits.append(per_z)

    assert total_splits == 519
    return slots38, slot_of_ej, slot_splits


def lean_streams_decode_sim(text: str, lengths: list[int]) -> list[int]:
    """Exact port of `Alias29.Streams.decode` (`src/ImageStreamCodec2752.lean`)."""
    raw = IS.decode(text)
    assert len(raw) == sum(lengths)
    off = 0
    out = []
    for n in lengths:
        v = int.from_bytes(raw[off : off + n], "little")
        out.append(v)
        off += n
    return out


def render_splits_lean(slot_splits: list[list[list[tuple[int, int]]]]) -> str:
    counts_packed = 0
    shift = 0
    raw_bytes = bytearray()
    for per_z in slot_splits:
        for cuts in per_z:
            c = len(cuts)
            assert 1 <= c <= 4
            counts_packed |= (c - 1) << shift
            shift += 2
            for mask, cut in cuts:
                w = mask | (cut << 8)
                raw_bytes.extend(w.to_bytes(28, "little"))

    assert shift == 266 * 2 and len(raw_bytes) == 519 * 28
    encoded = IS.encode(bytes(raw_bytes))
    assert '"' not in encoded and "\\" not in encoded and "\n" not in encoded

    # Round-trip check against exact Lean unpackAll logic
    words = lean_streams_decode_sim(encoded, [28] * 519)
    idx = 0
    c_tmp = counts_packed
    for s in range(38):
        for z in range(7):
            cnt = (c_tmp & 3) + 1
            c_tmp >>= 2
            got = [(words[idx + k] & 0xFF, words[idx + k] >> 8) for k in range(cnt)]
            assert got == slot_splits[s][z]
            idx += cnt
    assert idx == 519 and c_tmp == 0

    return f"""import ImageStreamCodec2752

/-! Generated by `generators/retained_front_612_2752.py`.
Unpacks the 519 optimal 220-bit `(mask, cut)` splits across the 38 queried `b = false` front slots
(`266` entries) via `Alias29.Streams.decode`. -/

namespace Uniform2752RetainedFrontSplits
set_option autoImplicit false
set_option Elab.async false

namespace FastLit
open Lean

scoped instance (priority := high) natToExpr : ToExpr Nat where
  toTypeExpr := .const ``Nat []
  toExpr n := mkRawNatLit n

end FastLit

private def splitCounts : Nat := 0x{counts_packed:x}

private def splitStream : String :=
  "{encoded}"

private def takeSplits : Nat → List Nat → List (Nat × Nat) × List Nat
  | 0, ws => ([], ws)
  | _ + 1, [] => ([], [])
  | k + 1, w :: ws =>
    let r := takeSplits k ws
    ((w % 256, w >>> 8) :: r.1, r.2)

private def unpackSlot : Nat → Nat → List Nat → List (List (Nat × Nat)) × List Nat
  | 0, _, ws => ([], ws)
  | z + 1, counts, ws =>
    let sp := takeSplits ((counts % 4) + 1) ws
    let more := unpackSlot z (counts >>> 2) sp.2
    (sp.1 :: more.1, more.2)

private def unpackAll : Nat → Nat → List Nat → List (List (List (Nat × Nat)))
  | 0, _, _ => []
  | s + 1, counts, ws =>
    let slot := unpackSlot 7 counts ws
    slot.1 :: unpackAll s (counts >>> 14) slot.2

open FastLit in
noncomputable def slotSplits : List (List (List (Nat × Nat))) := eval%
  unpackAll 38 splitCounts (Alias29.Streams.decode splitStream (List.replicate 519 28))

end Uniform2752RetainedFrontSplits
"""


def render_rates_lean(shard_idx: int, rates_slice: tuple[int, ...], slots38: list[tuple[int, int, int]]) -> str:
    lines = [
        "import Uniform2752RetainedFrontRateCheck",
        "",
        f"/-! Generated by `generators/retained_front_612_2752.py` (rate shard {shard_idx}: rates {list(rates_slice)}). -/",
        "",
        "namespace Uniform2752RetainedFrontRateCheck",
        "open Uniform2752FrontTotal",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000",
        "",
    ]
    prints: list[str] = []
    for r in rates_slice:
        r_slots = [(s, first, fidx) for s, (sr, first, fidx) in enumerate(slots38) if sr == r]
        assert r_slots
        m_list = ", ".join(f"({s}, {first})" for s, first, _ in r_slots)
        e_list = ", ".join(f"({s}, {first}, front{fidx})" for s, first, fidx in r_slots)
        lines.append(f"def mSlots{r} : List (Nat × Nat) := [{m_list}]")
        lines.append(f"def eSlots{r} : List (Nat × Nat × Nat) := [{e_list}]")
        lines.append(f"theorem safe_{r} : safeRate {r} = true := by decide +kernel")
        lines.append(f"theorem main_{r} : checkMainSlots (finalWord {r}) mSlots{r} = true := by decide +kernel")
        lines.append(f"theorem extra_{r} : checkExtraSlots (extraMat {r} menuTable) eSlots{r} = true := by decide +kernel")
        lines.append("")
        prints.extend([f"#print axioms safe_{r}", f"#print axioms main_{r}", f"#print axioms extra_{r}"])
    lines.extend(prints)
    lines.append("end Uniform2752RetainedFrontRateCheck")
    lines.append("")
    return "\n".join(lines)


def mem_proof_expr(idx: int) -> str:
    # Build explicit List.Mem.tail _ (... (List.Mem.head _)) proof for idx-th element of a literal list
    expr = "List.Mem.head _"
    for _ in range(idx):
        expr = f"List.Mem.tail _ ({expr})"
    return expr


def render_ready_lean(
    slots38: list[tuple[int, int, int]],
    slot_of_ej: dict[tuple[int, int], int],
) -> str:
    # Pack 9 x 36 = 324 6-bit slot indices
    slot_packed = 0
    for e_idx, e in enumerate(ENDPOINTS):
        for j in range(36):
            s = slot_of_ej[(e, j)]
            assert 0 <= s < 38
            bit_off = 6 * (36 * e_idx + j)
            slot_packed |= s << bit_off

    slot_table_items = ",\n    ".join(
        f"({r}, {first}, Retained.Recorded.front{fidx})" for r, first, fidx in slots38
    )

    # Map each slot s -> (r, pos_in_r_slots)
    per_r_slots: dict[int, list[int]] = {}
    for s, (r, _, _) in enumerate(slots38):
        per_r_slots.setdefault(r, []).append(s)

    match_arms: list[str] = []
    for s, (r, first, fidx) in enumerate(slots38):
        pos = per_r_slots[r].index(s)
        mp = mem_proof_expr(pos)
        match_arms.append(
            f"  | {s}, z, _, hz => rate_slot_bound {r} safe_{r} mSlots{r} main_{r} eSlots{r} extra_{r} "
            f"{s} {first} Retained.Recorded.front{fidx} ({mp}) ({mp}) (by decide) K29 caps_K29 z hz"
        )
    match_arms.append("  | _ + 38, _, hs, _ => absurd hs (by omega)")
    match_body = "\n".join(match_arms)

    return f"""import Uniform2752InteriorBandSieveUpperRef
import Uniform2752LargeFirstBook29
import Uniform2752RetainedDated
import Uniform2752RetainedConcrete
import Uniform2752MarkedExits
import Uniform2752LargeFirstTotals
import Uniform2752RetainedFrontRates0
import Uniform2752RetainedFrontRates1
import Uniform2752RetainedFrontRates2
import Uniform2752RetainedFrontRates3
import Uniform2752RetainedFrontRates4

/-! Entry 49 (`3.2.3.1 · RetainedFront612`): the 612 endpoint/date/flag front comparisons.
Generated by `generators/retained_front_612_2752.py` (`RetainedTablesFront2752.md`,
`RetainedFrontSieve2752.md`). -/

namespace Uniform2752RetainedFrontSieve
open Uniform2752InteriorBandSieveUpperRef
open Uniform2752RetainedFrontRateCheck
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
set_option autoImplicit false
set_option Elab.async false

/-- `known(29)` of the sieve: the Q29 book caps. -/
abbrev K29 : Nat → Nat := Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q29.K

/-- Entry `d` of `upper(29, r, max(0, 5 - j), b)`, on the `2^-224` grid. -/
def frontNumerator (r j : Nat) (b : Bool) (d : Nat) : Nat :=
  (upperRef 29 r (5 - j) b K29).getD d 0

private theorem caps_K29 :
    Uniform2752InteriorBandSieveShortRef.capsOf 29 K29 =
      Uniform2752RetainedFrontMain.caps29 := by decide +kernel

private theorem price_front_eq (e j : Nat) (b : Bool) (d : Fin 7) :
    (Retained.Recorded.price e j b).front d =
      FirstCover.Rank.Packed.Raw.read (Retained.Recorded.rates e j b).fronts 225 d.val := rfl

private theorem frontNumerator_true_eq (r j d : Nat) :
    frontNumerator r j true d =
      (upperRef 29 r (5 - j) true (fun _ => 0)).getD d 0 := rfl

private def endpointsList : List Nat := [1, 2, 3, 4, 5, 8, 13, 20, 33]

private theorem mem_endpointsList {{e : Nat}}
    (he : e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29)) :
    e ∈ endpointsList := by
  have h : e ∈ ({{1, 2, 3, 4, 5, 8, 13, 20, 33}} : Finset Nat) :=
    (show MiddleBand.endpoints false (FirstCover.fourth 1 29) =
      ({{1, 2, 3, 4, 5, 8, 13, 20, 33}} : Finset Nat) by decide +kernel) ▸ he
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def checkTrueCases : Bool :=
  endpointsList.all fun e =>
    (List.range 36).all fun j =>
      !(decide (4 ≤ j)) ||
        (List.range 7).all fun z =>
          decide ((upperRef 29 (Retained.Recorded.firstRate e j true) (5 - j) true (fun _ => 0)).getD z 0 ≤
            FirstCover.Rank.Packed.Raw.read (Retained.Recorded.rates e j true).fronts 225 z)

private theorem true_cases_ok : checkTrueCases = true := by decide +kernel

private def slotTable : List (Nat × Nat × Nat) :=
  [
    {slot_table_items}
  ]

private theorem slot_sieve_le : ∀ (s z : Nat), s < 38 → z < 7 →
    ((sieveRef 29 (slotTable.getD s (0, 0, 0)).1 K29).getD
      (slotTable.getD s (0, 0, 0)).2.1 []).getD z 0 ≤
      FirstCover.Rank.Packed.Raw.read (slotTable.getD s (0, 0, 0)).2.2 225 z
{match_body}

private def slotPacked : Nat := 0x{slot_packed:x}

private def endpointIdx (e : Nat) : Nat :=
  if e = 1 then 0 else if e = 2 then 1 else if e = 3 then 2 else if e = 4 then 3 else
  if e = 5 then 4 else if e = 8 then 5 else if e = 13 then 6 else if e = 20 then 7 else 8

private def slotOf (e j : Nat) : Nat :=
  (slotPacked >>> (6 * (36 * endpointIdx e + j))) % 64

private def checkFalseDispatch : Bool :=
  endpointsList.all fun e =>
    (List.range 36).all fun j =>
      let s := slotOf e j
      let entry := slotTable.getD s (0, 0, 0)
      decide (s < 38) &&
        ((decide (Retained.Recorded.firstRate e j false = entry.1) &&
          decide (min (5 - j) 2 = entry.2.1)) &&
         decide ((Retained.Recorded.rates e j false).fronts = entry.2.2))

private theorem false_dispatch_ok : checkFalseDispatch = true := by decide +kernel

/-- The 612 cases. -/
theorem front_le (e j : Nat) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29)) (hj : j < 36)
    (hb : FirstCover.supported 1 j b) (d : Fin 7) :
    frontNumerator (Retained.Recorded.firstRate e j b) j b d.val ≤
      (Retained.Recorded.price e j b).front d := by
  have heL := mem_endpointsList he
  cases b with
  | false =>
    have h0 : checkFalseDispatch = true := false_dispatch_ok
    unfold checkFalseDispatch at h0
    have h1 := List.all_eq_true.mp h0 e heL
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true] at h2
    obtain ⟨hs_b, ⟨⟨hr_b, hf_b⟩, hfr_b⟩⟩ := h2
    have hs : slotOf e j < 38 := of_decide_eq_true hs_b
    have hr : Retained.Recorded.firstRate e j false = (slotTable.getD (slotOf e j) (0, 0, 0)).1 :=
      of_decide_eq_true hr_b
    have hf : min (5 - j) 2 = (slotTable.getD (slotOf e j) (0, 0, 0)).2.1 :=
      of_decide_eq_true hf_b
    have hfr : (Retained.Recorded.rates e j false).fronts = (slotTable.getD (slotOf e j) (0, 0, 0)).2.2 :=
      of_decide_eq_true hfr_b
    have hfn : frontNumerator (Retained.Recorded.firstRate e j false) j false d.val =
        ((sieveRef 29 (Retained.Recorded.firstRate e j false) K29).getD (min (5 - j) 2) []).getD d.val 0 := rfl
    rw [hfn, price_front_eq, hr, hf, hfr]
    exact slot_sieve_le (slotOf e j) d.val hs d.isLt
  | true =>
    have h6 : 7 - 1 ≤ j + 2 := hb rfl
    have hj4 : 4 ≤ j := by omega
    have h0 : checkTrueCases = true := true_cases_ok
    unfold checkTrueCases at h0
    have h1 := List.all_eq_true.mp h0 e heL
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
    have hnot : (!(decide (4 ≤ j))) = false := by simp [hj4]
    rw [hnot, Bool.false_or] at h2
    have h3 := of_decide_eq_true (List.all_eq_true.mp h2 d.val (List.mem_range.mpr d.isLt))
    rw [frontNumerator_true_eq, price_front_eq]
    exact h3

theorem Ready2752.RetainedFront612.checked
  (e j : Nat) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29)) (hj : j < 36)
    (hb : FirstCover.supported 1 j b) (d : Fin 7) :
    frontNumerator (Retained.Recorded.firstRate e j b) j b d.val ≤
      (Retained.Recorded.price e j b).front d :=
  front_le e j b he hj hb d

#print axioms front_le
#print axioms Ready2752.RetainedFront612.checked

end Uniform2752RetainedFrontSieve
"""


def build_files() -> dict[Path, str]:
    slots38, slot_of_ej, slot_splits = compute_sieve_and_splits()
    out: dict[Path, str] = {}
    out[REPO_ROOT / "src/Uniform2752RetainedFrontSplits.lean"] = render_splits_lean(slot_splits)
    for k in range(5):
        r_slice = RATES20[4 * k : 4 * (k + 1)]
        out[REPO_ROOT / f"src/Uniform2752RetainedFrontRates{k}.lean"] = render_rates_lean(
            k, r_slice, slots38
        )
    out[REPO_ROOT / "src/RetainedFront612Ready2752.lean"] = render_ready_lean(slots38, slot_of_ej)
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true", help="Write generated Lean modules to src/")
    ap.add_argument("--check", action="store_true", help="Verify src/ matches generated Lean modules")
    args = ap.parse_args()
    if not args.write and not args.check:
        ap.error("Specify --write or --check")

    files = build_files()
    if args.write:
        for path, content in files.items():
            path.write_text(content, encoding="utf-8")
            print(f"Wrote {path.relative_to(REPO_ROOT)} ({len(content):,} B)")
    if args.check:
        for path, content in files.items():
            actual = path.read_text(encoding="utf-8")
            if actual != content:
                raise SystemExit(f"Mismatch in {path.relative_to(REPO_ROOT)}")
        print(f"Checked {len(files)} generated Lean files: OK ({sum(len(c) for c in files.values()):,} B total)")


if __name__ == "__main__":
    main()
