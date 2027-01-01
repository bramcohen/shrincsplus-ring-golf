#!/usr/bin/env python3
"""Generate `C5+.2` 17-load S1b slab modules (`2` files per load `q in 29..45` + `Uniform2752S1bAll.lean`).

Replaces the 47-file-per-load layout (`~800` files, 85 MenuShards, 187 SelTabs, partialW 320 + safeRate)
with `34` slab files + `1` assembly file using `Uniform2752S1bCheckFast` (`partialArr` + `univMenuAll` +
`4` hoisted `decide +kernel` declarations per load).

Usage:
  python3 -B generators/s1b_c5_slabs_2752.py --qs 29..45 --write
"""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "generators"))
sys.path.insert(0, str(REPO_ROOT / "docs/reduction/scripts"))

import s1b_load_group_2752 as base
import image_streams_2752 as IS

ENDPOINTS = base.ENDPOINTS


def render_load_data(data: dict) -> str:
    q = data["q"]
    caps = data["caps"]
    thrs = data["thresholds"]
    col_idx = data["col_idx"]
    choices = data["active_choices"]
    front_words = data["front_words"]
    slot_splits = data["slot_splits"]
    n_slots = len(slot_splits)
    total_splits = data["total_splits"]

    caps_str = ", ".join(str(x) for x in caps)
    thr_list = ", ".join(str(t) for t in thrs)
    col_idx_str = ", ".join(str(i) for i in col_idx)
    word_defs = "\n".join(
        f"private theorem words{t} : Sieve.Later.Words.complete TK {q} {t} = true := by decide +kernel"
        for t in thrs
    )
    word_names = ", ".join(f"words{t}" for t in thrs)
    choices_str = ",\n   ".join(
        f"({t}, [{', '.join('[' + ', '.join(str(x) for x in j) + ']' for j in choices[t])}])"
        for t in thrs
    )

    # Exact ImageStreamCodec2752 packing (same as render_front_splits_lean)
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
                raw_bytes.extend(w.to_bytes(29, "little"))
    assert shift == n_slots * 7 * 2 and len(raw_bytes) == total_splits * 29
    encoded = IS.encode(bytes(raw_bytes))
    assert '"' not in encoded and "\\" not in encoded and "\n" not in encoded
    assert IS.decode(encoded) == bytes(raw_bytes)

    # Pack all front_words via ImageStreamCodec2752
    front_ints = [base.encode_front(fw) for fw in front_words]
    front_b = max(1, max((x.bit_length() + 7) // 8 for x in front_ints))
    front_raw = b"".join(x.to_bytes(front_b, "little") for x in front_ints)
    assert len(front_raw) < 65536
    front_encoded = IS.encode(front_raw)
    assert '"' not in front_encoded and "\\" not in front_encoded and "\n" not in front_encoded
    assert IS.decode(front_encoded) == front_raw
    n_fronts = len(front_ints)

    lines = [
        f"import Uniform2752LargeFirstBook{q}",
        "import Uniform2752InteriorBandTariffCheck",
        "import Uniform2752InteriorBandPolyCover",
        "import Uniform2752InteriorBandWaveCoverage",
        "import Alias29WaveNumbers",
        "import ImageStreamCodec2752",
        "import Uniform2752S1bCheckFast",
        "",
        f"/-! `C5+.2` load-slab data for `q = {q}` (all 3 widths `k = 0, 1, 2`). -/",
        f"namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load{q}",
        "open Finset FirstCover Contacts MiddleBand Contacts.Sieve Contacts.Sieve.Small.FirstBooks",
        "open FirstCover.Rank.Packed FirstCover.Rank.Packed.S1b Retained.Compact",
        "open Uniform2752InteriorBandTariffCheck (TK)",
        "open Uniform2752InteriorBandSieveUpperRef Uniform2752FrontSplit",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Codec",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxHeartbeats 2400000",
        "set_option maxRecDepth 200000",
        "set_option exponentiation.threshold 1400",
        "",
        "namespace FastLit",
        "open Lean",
        "scoped instance (priority := high) natToExpr : ToExpr Nat where",
        "  toTypeExpr := .const ``Nat []",
        "  toExpr n := mkRawNatLit n",
        "end FastLit",
        "",
        f"def capsQ : List Nat := [{caps_str}]",
        f"theorem caps_K : capsOf {q} Q{q}.K = capsQ := by decide +kernel",
        f"def thresholds : List ℕ := [{thr_list}]",
        "private theorem threshold_dates : (List.range 36).all (fun s =>",
        f"    thresholds.contains ((Wave.coverage {q} Wave.cap{q} Q{q}.u Q{q}.d).getD s 0)) = true := by",
        "  decide +kernel",
        word_defs,
        f"private theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK {q}) = true := by",
        f"  simp only [thresholds, List.all_cons, List.all_nil, {word_names}, Bool.and_self]",
        "theorem words_complete (s : ℕ) (hs : s < 36) :",
        f"    Sieve.Later.Words.complete TK {q} ((Wave.coverage {q} Wave.cap{q} Q{q}.u Q{q}.d).getD s 0) = true := by",
        "  apply List.all_eq_true.mp threshold_words",
        "  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))",
        f"theorem wave_valid : Wave.valid {q} Wave.cap{q} := Wave.valid{q}",
        f"theorem cyclic_book : Wave.Cyclic.Book {q} Wave.cap{q} Q{q}.u Q{q}.d := Wave.Cyclic.witnessed Q{q}.scans_ok",
        "",
        f"def colIndex : List Nat := [{col_idx_str}]",
        "set_option maxRecDepth 100000 in",
        "set_option maxHeartbeats 0 in",
        f"def columns : List (List (List Nat × Nat)) := eval% [{thr_list}].map (Codec.laterRowQ {q})",
        f"private def choices : List (Nat × List (List Nat)) := [{choices_str}]",
        "set_option maxRecDepth 100000 in",
        "set_option maxHeartbeats 0 in",
        "def marked : List (List (List Nat × List (List Nat × Nat))) := eval%",
        f"  choices.map fun p => p.2.map fun j => (j, Codec.priceRowQ {q} p.1 j)",
        "",
        f"private def splitCounts : Nat := 0x{counts_packed:x}",
        f"private def splitStream : String := \"{encoded}\"",
        "private def takeSplits : Nat → List Nat → List (Nat × Nat) × List Nat",
        "  | 0, ws => ([], ws)",
        "  | _ + 1, [] => ([], [])",
        "  | k + 1, w :: ws =>",
        "    let r := takeSplits k ws",
        "    ((w % 256, w >>> 8) :: r.1, r.2)",
        "private def unpackSlot : Nat → Nat → List Nat → List (List (Nat × Nat)) × List Nat",
        "  | 0, _, ws => ([], ws)",
        "  | z + 1, counts, ws =>",
        "    let sp := takeSplits ((counts % 4) + 1) ws",
        "    let more := unpackSlot z (counts >>> 2) sp.2",
        "    (sp.1 :: more.1, more.2)",
        "private def unpackAll : Nat → Nat → List Nat → List (List (List (Nat × Nat)))",
        "  | 0, _, _ => []",
        "  | s + 1, counts, ws =>",
        "    let slot := unpackSlot 7 counts ws",
        "    slot.1 :: unpackAll s (counts >>> 14) slot.2",
        "open FastLit in",
        "noncomputable def slotSplits : List (List (List (Nat × Nat))) := eval%",
        f"  unpackAll {n_slots} splitCounts (Alias29.Streams.decode splitStream (List.replicate {total_splits} 29))",
        "",
        f'private def frontStream : String := "{front_encoded}"',
        "open FastLit in",
        "def fronts : List Nat := eval%",
        f"  (Alias29.Streams.decode frontStream (List.replicate {n_fronts} {front_b})).map Codec.readFront",
        "",
        "private def decodeAllPrices : Nat → List Nat → List Nat → List (List Nat)",
        "  | 0, _, _ => []",
        "  | n + 1, prev, cs =>",
        "    let cur := List.zipWith decodeDate (cs.take 72) prev",
        "    cur :: decodeAllPrices n cur (cs.drop 72)",
        "",
        "private def epIdx (e : Nat) : Nat :=",
        "  match e with | 1 => 0 | 2 => 1 | 3 => 2 | 5 => 3 | 8 => 4 | 13 => 5 | 20 => 6 | 33 => 7 | _ => 8",
        "",
    ]

    for k in (0, 1, 2):
        cell = data["cells"][k]
        min_triple = cell["min_triple"]
        n_cases = cell["n_cases"]
        shift_amt = cell["shift"]
        dated_by_e = cell["dated_by_e"]
        blocks_by_e = cell["blocks_by_e"]
        guards_by_e = cell["guards_by_e"]
        fidx_by_e = cell["fidx_by_e"]
        early_units = cell["early_units"]
        mid_units = cell["mid_units"]
        n_early_per_e = min_triple + 2 * (26 - min_triple)

        lines.append(f"/-! ### Width `k = {k}` data -/")
        lines.append(f"namespace K{k}")
        prev = [0] * 72
        all_codes: list[int] = []
        for e in ENDPOINTS:
            a = dated_by_e[e]
            all_codes.extend(base.encode_date(a[i], prev[i]) for i in range(72))
            prev = a
        price_b = max(1, max((c.bit_length() + 7) // 8 for c in all_codes))
        price_raw = b"".join(c.to_bytes(price_b, "little") for c in all_codes)
        assert len(price_raw) < 65536, f"q={q} k={k} price_raw={len(price_raw)}"
        price_encoded = IS.encode(price_raw)
        assert '"' not in price_encoded and "\\" not in price_encoded
        assert IS.decode(price_encoded) == price_raw

        lines.append(f'private def pricesStream : String := "{price_encoded}"')
        lines.append("open FastLit in")
        lines.append("private def allPrices : List (List Nat) := eval%")
        lines.append(f"  decodeAllPrices 8 (List.replicate 72 0) (Alias29.Streams.decode pricesStream (List.replicate 576 {price_b}))")
        lines.append("def datedRow (e j : Nat) (b : Bool) : Nat := (allPrices.getD (epIdx e) []).getD (2 * j + b.toNat) 0")
        lines.append("def dated (e j : Nat) (b : Bool) (s : Nat) : Nat := (datedRow e j b >>> (16 * s)) % 65536")

        dict_ids: dict[int, int] = {}
        header_words: list[int] = []
        for e in ENDPOINTS:
            for i in range(n_cases):
                g = guards_by_e[e][i]
                h = g
                for z_idx, bw in enumerate(blocks_by_e[e][i]):
                    code = dict_ids.setdefault(bw, len(dict_ids))
                    assert code < 2048
                    h += code << (16 + 11 * z_idx)
                header_words.append(h)
        dict_packed = sum(bw << (32 * idx) for bw, idx in dict_ids.items())
        headers_packed = sum(h << (126 * idx) for idx, h in enumerate(header_words))
        early_packed = sum(u << (cell["unit_bits"] * i) for i, u in enumerate(early_units))
        mid_packed = sum(u << (cell["unit_bits"] * i) for i, u in enumerate(mid_units))
        ub = cell["unit_bits"]

        misc_vals = [dict_packed, headers_packed, early_packed, mid_packed]
        misc_lens = [max(1, (v.bit_length() + 7) // 8) for v in misc_vals]
        misc_raw = b"".join(v.to_bytes(n, "little") for v, n in zip(misc_vals, misc_lens))
        assert len(misc_raw) < 65536, f"q={q} k={k} misc_raw={len(misc_raw)}"
        misc_encoded = IS.encode(misc_raw)
        assert '"' not in misc_encoded and "\\" not in misc_encoded
        assert IS.decode(misc_encoded) == misc_raw
        misc_lens_str = ", ".join(str(n) for n in misc_lens)

        lines.append(f'private def miscStream : String := "{misc_encoded}"')
        lines.append("open FastLit in")
        lines.append(f"private def miscNats : List Nat := eval% Alias29.Streams.decode miscStream [{misc_lens_str}]")
        lines.append("private def blockDict : Nat := miscNats.getD 0 0")
        lines.append("private def headersData : Nat := miscNats.getD 1 0")

        fidx_rows = ", ".join(
            "[" + ",".join(str(fi) for fi in fidx_by_e[e]) + "]"
            for e in ENDPOINTS
        )
        lines.append(f"private def fidxTable : List (List Nat) := [{fidx_rows}]")
        lines.append("set_option maxHeartbeats 0 in")
        lines.append("open FastLit in")
        lines.append("private def allEntries : List (List (Nat × Nat × Nat)) := eval%")
        lines.append(f"  [1, 2, 3, 5, 8, 13, 20, 33].map fun e => readRawListQ columns colIndex dated blockDict headersData {min_triple} e")
        lines.append("def rates (e j : Nat) (b : Bool) : Raw :=")
        lines.append("  let ei := min (epIdx e) 7")
        lines.append(f"  let i := caseIdx {min_triple} j b")
        lines.append("  let x := (allEntries.getD ei []).getD i (0, 0, 0)")
        lines.append("  ⟨x.1, x.2.1, x.2.2, fronts.getD ((fidxTable.getD ei []).getD i 0) 0⟩")

        lines.append("private def donors (e : Nat) : List Nat :=")
        lines.append("  (List.range 72).map fun i =>")
        lines.append(f"    donorWordQ columns marked colIndex {min_triple} (dated e (i / 2) (decide (i % 2 = 1))) (rates e (i / 2) (decide (i % 2 = 1))).prices e (i / 2) (decide (i % 2 = 1))")
        lines.append("set_option maxHeartbeats 0 in")
        lines.append("open FastLit in")
        lines.append("private def allWords : List (List Nat) := eval% [1, 2, 3, 5, 8, 13, 20, 33].map donors")
        lines.append("def donorRow (e j : Nat) (b : Bool) : Nat := (allWords.getD (epIdx e) []).getD (2 * j + b.toNat) 0")
        lines.append("def cellData : CellData := ⟨datedRow, rates, donorRow⟩")

        lines.append("def early : List Item :=")
        lines.append(f"  (List.range (8 * {n_early_per_e})).map fun i =>")
        lines.append(f"    let r := i % {n_early_per_e}")
        lines.append(f"    let j := if r < {min_triple} then r else {min_triple} + (r - {min_triple}) / 2")
        lines.append(f"    let b := decide ({min_triple} ≤ r ∧ (r - {min_triple}) % 2 = 1)")
        lines.append(f"    ⟨[1, 2, 3, 5, 8, 13, 20, 33].getD (i / {n_early_per_e}) 0, j, b, ((miscNats.getD 2 0 >>> ({ub} * i)) % 2 ^ {ub}) <<< {shift_amt}⟩")
        lines.append("def middle : List Item :=")
        lines.append("  (List.range (8 * 20)).map fun i =>")
        lines.append("    let r := i % 20")
        lines.append("    let t := r + 52")
        lines.append(f"    ⟨[1, 2, 3, 5, 8, 13, 20, 33].getD (i / 20) 0, t / 2, decide (t % 2 = 1), ((miscNats.getD 3 0 >>> ({ub} * i)) % 2 ^ {ub}) <<< {shift_amt}⟩")
        lines.append(f"end K{k}")
        lines.append("")

    lines.append("def cellDataOf (k : Fin 3) : CellData :=")
    lines.append("  match k.val with | 0 => K0.cellData | 1 => K1.cellData | _ => K2.cellData")
    lines.append("def earlyOf (k : Fin 3) : List Item :=")
    lines.append("  match k.val with | 0 => K0.early | 1 => K1.early | _ => K2.early")
    lines.append("def middleOf (k : Fin 3) : List Item :=")
    lines.append("  match k.val with | 0 => K0.middle | 1 => K1.middle | _ => K2.middle")
    lines.append("")
    lines.append("#print axioms caps_K")
    lines.append("#print axioms words_complete")
    lines.append("#print axioms wave_valid")
    lines.append("#print axioms cyclic_book")
    lines.append(f"end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load{q}")
    return "\n".join(lines) + "\n"


def render_load_check(data: dict) -> str:
    q = data["q"]
    slots = data["slots"]
    rates_all = data["rates_all"]

    by_r: dict[int, list[tuple[int, int, int]]] = {r: [] for r in rates_all}
    for s_idx, (r, first, fidx) in enumerate(slots):
        by_r[r].append((s_idx, first, fidx))

    rate_spec_lines = []
    for r in rates_all:
        ms = ", ".join(f"({s_idx}, {first})" for s_idx, first, _ in by_r[r])
        es = ", ".join(f"({s_idx}, {first}, fronts.getD {fidx} 0)" for s_idx, first, fidx in by_r[r])
        rate_spec_lines.append(f"    ({r}, [{ms}], [{es}])")
    rate_specs_str = ",\n".join(rate_spec_lines)

    slot_table_lines = [f"    ({r}, {first}, fronts.getD {fidx} 0)" for (r, first, fidx) in slots]
    slot_table_str = ",\n".join(slot_table_lines)

    rf_to_slot = data["rf_to_slot"]
    slot_of_ej_blocks = []
    for k in (0, 1, 2):
        slot_by_ej = data["cells"][k]["slot_by_ej"]
        rows = ",\n      ".join(
            "[" + ", ".join(str(rf_to_slot[slot_by_ej[(e, j)]]) for j in range(36)) + "]"
            for e in ENDPOINTS
        )
        slot_of_ej_blocks.append(f"  | {k if k < 2 else '_'} =>\n    [\n      {rows}\n    ]")
    slot_of_ej_str = "\n".join(slot_of_ej_blocks)

    slot_cases = []
    for s_idx, (r, first, fidx) in enumerate(slots):
        slot_cases.append(
            f"  · exact CheckFrontFast.rate_slot_bound_fast {q} capsQ slotSplits rateSpecs front_ok "
            f"{r} _ _ (by decide) {s_idx} {first} (fronts.getD {fidx} 0) (by decide) (by decide) (by omega) "
            f"Contacts.Sieve.Small.FirstBooks.Q{q}.K caps_K z hz"
        )
    slot_cases_str = "\n".join(slot_cases)

    return f"""import Uniform2752S1bLoad{q}Data

/-! `C5+.2` load-slab verification for `q = {q}` (`4` hoisted `decide +kernel` declarations
covering all `3` widths `k = 0, 1, 2`, `8` endpoints, and `36` dates `j < 36`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load{q}
open Finset FirstCover Contacts Batch MiddleBand
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Uniform2752InteriorBandSieveUpperRef
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

private def endpointsList : List Nat := [1, 2, 3, 5, 8, 13, 20, 33]

private def rateSpecs : List (Nat × List (Nat × Nat) × List (Nat × Nat × Nat)) :=
  [
{rate_specs_str}
  ]

private def slotTable : List (Nat × Nat × Nat) :=
  [
{slot_table_str}
  ]

private def slotOfEJ (k : Fin 3) : List (List Nat) :=
  match k.val with
{slot_of_ej_str}

/-- Hoisted decl 1/4: all `b = false` front rates via `partialArr` + `univMenuAll`. -/
theorem front_ok : CheckFrontFast.checkFrontLoad {q} capsQ slotSplits rateSpecs = true := by
  decide +kernel

/-- Hoisted decl 2/4: all `3 × 8` `(k, e)` selection checks (0 `SelTab` files). -/
theorem sel_ok :
    CheckSelFast.checkSelLoad {q} Wave.cap{q} Contacts.Sieve.Small.FirstBooks.Q{q}.u
      Contacts.Sieve.Small.FirstBooks.Q{q}.d cellDataOf endpointsList = true := by
  decide +kernel

/-- Hoisted decl 3/4: all `3 × 8` `(k, e)` transport checks. -/
theorem trans_ok : CheckTransFast.checkTransLoad {q} cellDataOf endpointsList = true := by
  decide +kernel

private def checkDispatch : Bool :=
  (List.finRange 3).all fun k =>
    (List.range 8).all fun ei =>
      let e := endpointsList.getD ei 0
      (List.range 36).all fun j =>
        let s := ((slotOfEJ k).getD ei []).getD j 0
        let entry := slotTable.getD s (0, 0, 0)
        decide (s < {len(slots)}) &&
        decide (entry.1 = (cellDataOf k).firstRate e j false) &&
        decide (entry.2.1 = min (6 - k.val - j) 2) &&
        decide (entry.2.2 = ((cellDataOf k).rates e j false).fronts) &&
        (!(decide (5 - k.val ≤ j)) ||
          (List.range 7).all fun z =>
            decide ((upperRef {q} ((cellDataOf k).firstRate e j true) (6 - k.val - j) true (fun _ => 0)).getD z 0 ≤
              FirstCover.Rank.Packed.Raw.read ((cellDataOf k).rates e j true).fronts 225 z))

/-- Hoisted decl 4/4: all `3 × 8 × 36` concrete budgets, sides, caps, and front dispatch. -/
theorem concrete_and_dispatch_ok :
    CheckConcreteFast.checkConcreteLoad {q} cellDataOf earlyOf middleOf endpointsList &&
      checkDispatch = true := by
  decide +kernel

private theorem slot_bound (s : Nat) (hs : s < {len(slots)}) (z : Nat) (hz : z < 7) :
    let entry := slotTable.getD s (0, 0, 0)
    ((sieveRef {q} entry.1 Contacts.Sieve.Small.FirstBooks.Q{q}.K).getD entry.2.1 []).getD z 0 ≤
      FirstCover.Rank.Packed.Raw.read entry.2.2 225 z := by
  interval_cases s
{slot_cases_str}

private theorem endpoints_mem (k : Fin 3) (e : ℕ)
    (he : e ∈ MiddleBand.endpoints false (fourth k {q})) : e ∈ endpointsList := by
  have h : e ∈ ({{1, 2, 3, 5, 8, 13, 20, 33}} : Finset ℕ) := by
    have hEq : MiddleBand.endpoints false (fourth k {q}) = ({{1, 2, 3, 5, 8, 13, 20, 33}} : Finset ℕ) := by
      fin_cases k <;> decide +kernel
    rwa [hEq] at he
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem tables_all (k : Fin 3) :
    (cellDataOf k).Tables k {q} Wave.cap{q} Contacts.Sieve.Small.FirstBooks.Q{q}.u
      Contacts.Sieve.Small.FirstBooks.Q{q}.d (earlyOf k) (middleOf k) := by
  have hcd := Bool.and_eq_true_iff.mp concrete_and_dispatch_ok
  have hconc := CheckConcreteFast.concrete_of_load hcd.1 k
  have hdisp := hcd.2
  refine
    {{ wave_valid := wave_valid
       cyclic_book := cyclic_book
       words := words_complete
       side := fun e he j hj b hb => (hconc.2.2 e (endpoints_mem k e he) j hj b hb).1
       front := fun e he j hj b hb => ?_
       middle := fun e he j hj b hb s hjs hs =>
         CheckSelFast.selection_of_load sel_ok k (endpoints_mem k e he) hj hb hjs hs
       transport := fun e he j hj b hb =>
         CheckTransFast.transport_of_load trans_ok k (endpoints_mem k e he) hj hb
       budget_early := fun e he j hj b hb => by
         have hc := hconc.2.2 e (endpoints_mem k e he) j (hj.trans (by decide)) b hb
         simpa [hj] using And.intro hc.2.1 hc.2.2
       budget_middle := fun e he j hlo hhi b hb => by
         have hc := hconc.2.2 e (endpoints_mem k e he) j hhi b hb
         have hn : ¬ j < 26 := by omega
         simpa [hn] using And.intro hc.2.1 hc.2.2
       early_cap := hconc.1
       middle_cap := hconc.2.1 }}
  intro i
  have hm := endpoints_mem k e he
  rcases List.mem_iff_getElem.mp hm with ⟨ei, hei8, rfl⟩
  have h1 := List.all_eq_true.mp hdisp k (List.mem_finRange k)
  have h2 := List.all_eq_true.mp h1 ei (List.mem_range.mpr hei8)
  have h3 := List.all_eq_true.mp h2 j (List.mem_range.mpr hj)
  have heEq : endpointsList.getD ei 0 = endpointsList[ei] := by
    simp [List.getD_eq_getElem?_getD, hei8]
  rw [heEq] at h3
  simp only [Bool.and_eq_true] at h3
  obtain ⟨⟨⟨⟨hs, hr⟩, hf⟩, hfw⟩, htrue⟩ := h3
  change (upperRef {q} ((cellDataOf k).firstRate endpointsList[ei] j b) (6 - k.val - j) b
    Contacts.Sieve.Small.FirstBooks.Q{q}.K).getD i.val 0 ≤
    FirstCover.Rank.Packed.Raw.read ((cellDataOf k).rates endpointsList[ei] j b).fronts 225 i.val
  cases b
  · have hsb := slot_bound (((slotOfEJ k).getD ei []).getD j 0) (of_decide_eq_true hs) i.val i.isLt
    dsimp only at hsb
    rw [of_decide_eq_true hr, of_decide_eq_true hf, of_decide_eq_true hfw] at hsb
    simpa [upperRef] using hsb
  · have hjlo : 5 - k.val ≤ j := by
      unfold FirstCover.supported at hb
      simp at hb; omega
    simp only [hjlo, decide_true, Bool.not_true, Bool.false_or] at htrue
    exact of_decide_eq_true (List.all_eq_true.mp htrue i.val (List.mem_range.mpr i.isLt))

theorem first_retained (k : Fin 3) :
    W k {q} * ((∑ j ∈ range 26, prob {q} (fun a r =>
      deepAt j k {q} a r ∧ MiddleBand.allowed (MiddleBand.physical k {q}) a r)) +
        spillS (Event.width k) {q}) ≤ firstPrice k {q} :=
  (cellDataOf k).first_bound_of_tables (by decide) (by decide) (tables_all k)

theorem middle_retained (k : Fin 3) :
    W k {q} * (∑ j ∈ Ico 26 36, prob {q} (fun a r =>
      deepAt j k {q} a r ∧ MiddleBand.allowed (MiddleBand.physical k {q}) a r)) ≤
      midPrice k {q} :=
  (cellDataOf k).middle_bound_of_tables (by decide) (by decide) (tables_all k)

#print axioms front_ok
#print axioms sel_ok
#print axioms trans_ok
#print axioms concrete_and_dispatch_ok
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Load{q}
"""


def render_all_assembly(qs: list[int]) -> str:
    imports = "\n".join(f"import Uniform2752S1bLoad{q}" for q in qs)
    first_cases = "\n".join(f"  · exact S1b.Load{q}.first_retained k" for q in qs)
    mid_cases = "\n".join(f"  · exact S1b.Load{q}.middle_retained k" for q in qs)
    return f"""{imports}

/-!
# Complete `HeavyInputs.firstRetained` (`3.2`) and `HeavyInputs.middleRetained` (`3.3`)

Discharges all `51` low-heavy cells (`k : Fin 3`, `q ∈ 29..45`) at their exact
`Uniform2752FinalAssembly2752.lean:39,43` types via the `17` `C5+.2` load slabs.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset Contacts Paths Batch MiddleBand
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem firstRetained_closed :
    ∀ k i, i ∈ range 98 → live k i → i + 1 < 46 →
      W k (i + 1) * ((∑ j ∈ range 26, prob (i + 1) (fun a r =>
        deepAt j k (i + 1) a r ∧ MiddleBand.allowed (MiddleBand.physical k (i + 1)) a r)) +
          spillS (Event.width k) (i + 1)) ≤ firstPrice k (i + 1) := by
  intro k i _ hlive hhi
  have hlo : 28 < i + 1 := hlive.1
  have heq : i + 1 = 29 ∨ i + 1 = 30 ∨ i + 1 = 31 ∨ i + 1 = 32 ∨ i + 1 = 33 ∨
      i + 1 = 34 ∨ i + 1 = 35 ∨ i + 1 = 36 ∨ i + 1 = 37 ∨ i + 1 = 38 ∨
      i + 1 = 39 ∨ i + 1 = 40 ∨ i + 1 = 41 ∨ i + 1 = 42 ∨ i + 1 = 43 ∨
      i + 1 = 44 ∨ i + 1 = 45 := by omega
  rcases heq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
{first_cases}

theorem middleRetained_closed :
    ∀ k i, i ∈ range 98 → live k i → i + 1 < 46 →
      W k (i + 1) * (∑ j ∈ Ico 26 36, prob (i + 1) (fun a r =>
        deepAt j k (i + 1) a r ∧ MiddleBand.allowed (MiddleBand.physical k (i + 1)) a r)) ≤
        midPrice k (i + 1) := by
  intro k i _ hlive hhi
  have hlo : 28 < i + 1 := hlive.1
  have heq : i + 1 = 29 ∨ i + 1 = 30 ∨ i + 1 = 31 ∨ i + 1 = 32 ∨ i + 1 = 33 ∨
      i + 1 = 34 ∨ i + 1 = 35 ∨ i + 1 = 36 ∨ i + 1 = 37 ∨ i + 1 = 38 ∨
      i + 1 = 39 ∨ i + 1 = 40 ∨ i + 1 = 41 ∨ i + 1 = 42 ∨ i + 1 = 43 ∨
      i + 1 = 44 ∨ i + 1 = 45 := by omega
  rcases heq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
{mid_cases}

#print axioms firstRetained_closed
#print axioms middleRetained_closed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
"""


def _gen_one(args_tuple: tuple[int, bool]) -> tuple[int, int, int, int, int]:
    q, write = args_tuple
    data = base.collect_load_data(q, include_k1_q29=True)
    data_lean = render_load_data(data)
    check_lean = render_load_check(data)
    b_d = len(data_lean.encode("utf-8"))
    b_c = len(check_lean.encode("utf-8"))
    if write:
        src_dir = REPO_ROOT / "src"
        (src_dir / f"Uniform2752S1bLoad{q}Data.lean").write_text(data_lean, encoding="utf-8")
        (src_dir / f"Uniform2752S1bLoad{q}.lean").write_text(check_lean, encoding="utf-8")
    return (q, b_d, b_c, len(data["rates_all"]), len(data["slots"]))


def main() -> None:
    from concurrent.futures import ProcessPoolExecutor

    ap = argparse.ArgumentParser()
    ap.add_argument("--qs", default="29..45", help="e.g. 30 or 29..45")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()

    if ".." in args.qs:
        lo, hi = map(int, args.qs.split(".."))
        qs = list(range(lo, hi + 1))
    else:
        qs = [int(x) for x in args.qs.split(",")]

    src_dir = REPO_ROOT / "src"
    total_bytes = 0
    total_files = 0
    with ProcessPoolExecutor(max_workers=min(args.workers, len(qs))) as ex:
        for q, b_d, b_c, n_r, n_s in ex.map(_gen_one, [(q, args.write) for q in qs]):
            total_bytes += b_d + b_c
            total_files += 2
            print(f"[q={q}] Data={b_d:,} B, Check={b_c:,} B (rates={n_r}, slots={n_s})", flush=True)

    if qs == list(range(29, 46)):
        asm = render_all_assembly(qs)
        total_bytes += len(asm.encode("utf-8"))
        total_files += 1
        if args.write:
            (src_dir / "Uniform2752S1bAll.lean").write_text(asm, encoding="utf-8")

    print(f"TOTAL: {total_files} files, {total_bytes:,} bytes", flush=True)


if __name__ == "__main__":
    main()
