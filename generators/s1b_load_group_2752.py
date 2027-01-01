#!/usr/bin/env python3
"""Generate S1b FirstCover/Tables Lean modules for one load group `q` (all widths `k in {0, 1, 2}`).

Usage:
  python3 -B generators/s1b_load_group_2752.py --q 30 --write
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from math import ceil, prod
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "docs/reduction/scripts"))
sys.path.insert(0, str(REPO_ROOT / "generators"))

import RetainedFrontSieve2752 as RFS
import Uniform2754WorkerThreeEarly as early
import Uniform2754WorkerThreeEarlySieve as S
import Uniform2754WorkerThreeRetainedH12752 as H1
import image_streams_2752 as IS

ENDPOINTS = (1, 2, 3, 5, 8, 13, 20, 33)
WIDTHS = (16, 32, 64)
DATE_WIDTHS = (1, 3, 6, 12)


def encode_date(a: int, b: int) -> int:
    z = shift = d = 0
    for i in range(46):
        e = ((a >> (16 * i)) % 65536) - ((b >> (16 * i)) % 65536)
        v = e - d
        d = e
        if v == 0:
            shift += 1
        else:
            r = 2 * (abs(v) - 1) + (v < 0)
            j = next(idx for idx, w in enumerate(DATE_WIDTHS) if r < (1 << w))
            z += (1 + 2 * j + 8 * r) << shift
            shift += 3 + DATE_WIDTHS[j]
    return z


def decode_date(z: int, b: int) -> int:
    a = d = 0
    for i in range(46):
        if z % 2:
            w = DATE_WIDTHS[(z >> 1) % 4]
            r = (z >> 3) % (1 << w)
            v = r // 2 + 1
            d = (d + (v if r % 2 == 0 else 65536 - v)) % 65536
            z >>= 3 + w
        else:
            z >>= 1
        a += (((b >> (16 * i)) + d) % 65536) << (16 * i)
    assert z == 0
    return a


def encode_front(front_word: int) -> int:
    """Inverse of `Codec.readFront`: 7 x 225-bit lanes -> variable-width packed Nat."""
    out = 0
    shift = 0
    lane_mask = (1 << 225) - 1
    for i in range(7):
        v = (front_word >> (225 * i)) & lane_mask
        chosen_w = None
        for w in (3, 2, 1, 0):
            if v < (1 << (224 - 16 * w)):
                chosen_w = w
                break
        assert chosen_w is not None, f"front lane {i} >= 2^224: {v}"
        out |= (chosen_w | (v << 2)) << shift
        shift += 2 + 224 - 16 * chosen_w
    # Round-trip check
    rest = out
    res = 0
    for i in range(7):
        w = rest % 4
        v = (rest >> 2) % (1 << (224 - 16 * w))
        res += v << (225 * i)
        rest >>= 2 + 224 - 16 * w
    assert res == front_word and rest == 0
    return out


def pack_front_tuple(front_tuple: tuple[int, ...]) -> int:
    assert len(front_tuple) <= 7
    word = 0
    for i, v in enumerate(front_tuple):
        assert 0 <= v < (1 << 224)
        word |= v << (225 * i)
    return word


def pack_dated_word(p_dates: tuple[int, ...]) -> int:
    assert len(p_dates) == 46
    w = 0
    for s, v in enumerate(p_dates):
        assert 0 <= v < 65536
        w |= v << (16 * s)
    return w


def pack_blocks_list(rates_4x44: tuple[tuple[int, ...], ...]) -> list[int]:
    """Return 10 28-bit block words for z = 1..10 (z = 0 is always 0)."""
    # Verify z = 0 is 0
    for g in range(4):
        assert max(rates_4x44[g][0:4]) == 0
    words = []
    for z in range(1, 11):
        bw = 0
        for g in range(4):
            val = max((rates_4x44[g][4 * z + i] + 31) // 32 for i in range(4))
            assert 0 <= val < 256, f"block price {val} >= 256 at z={z}, g={g}"
            bw |= val << (8 * g)
        words.append(bw)
    return words


def collect_load_data(q: int, include_k1_q29: bool = False):
    H1.guard_counts()
    weights = H1.row_weights()
    caps = list(S.caps(q))
    cov = list(early.prices.F.coverage(q))
    thresholds = sorted(set(cov))
    col_idx = [thresholds.index(c) for c in cov]

    # Precompute expansions for winning marked patterns
    expansions = {c: early.prices.expansion(q, c) for c in thresholds}
    active_choices: dict[int, set[tuple[int, ...]]] = {c: set() for c in thresholds}

    # Global deduplicated fronts & b=false slots across all 3 widths
    front_word_to_idx: dict[int, int] = {}
    front_words: list[int] = []

    def get_front_idx(fw: int) -> int:
        if fw not in front_word_to_idx:
            front_word_to_idx[fw] = len(front_words)
            front_words.append(fw)
        return front_word_to_idx[fw]

    rf_to_fidx: dict[tuple[int, int], int] = {}

    cells = {}
    for k, u in enumerate(WIDTHS):
        if (k, q) == (1, 29) and not include_k1_q29:
            continue
        first = 7 - k
        min_triple = 5 - k
        shift = 56 + (4 + k) * q
        denom = (u ** q) * (1 << 200)

        dated_by_e: dict[int, list[int]] = {e: [0] * 72 for e in ENDPOINTS}
        blocks_by_e: dict[int, list[list[int]]] = {}
        guards_by_e: dict[int, list[int]] = {}
        fidx_by_e: dict[int, list[int]] = {}
        slot_by_ej: dict[tuple[int, int], tuple[int, int]] = {}
        early_units: list[int] = []
        mid_units: list[int] = []
        tot_early = 0
        tot_mid = 0
        max_unit_bits = 0

        n_cases = min_triple + 2 * (36 - min_triple)
        for e_idx, e in enumerate(ENDPOINTS):
            p_prev = 0 if e_idx == 0 else ENDPOINTS[e_idx - 1]
            blocks_list: list[list[int]] = []
            guards_list: list[int] = []
            fidx_list: list[int] = []
            for i in range(n_cases):
                if i < min_triple:
                    j, triple = i, False
                else:
                    j = min_triple + (i - min_triple) // 2
                    triple = ((i - min_triple) % 2 == 1)
                r, rates, guard, costs, p_dates, donors = early.prices.dated(u, q, e, j, triple)
                middle = j >= 26
                bonus = H1.GUARDS[j - 26][not triple] if middle else 0
                guard = tuple(x + bonus for x in guard)
                assert 0 <= guard[0] < 256 and 0 <= guard[1] < 256
                front_tup = early.sieve.upper(q, r, max(0, first - j - 1), triple)
                fw = pack_front_tuple(front_tup)
                fidx = get_front_idx(fw)

                if not triple:
                    rf = (r, min(max(0, first - j - 1), 2))
                    if rf in rf_to_fidx:
                        assert rf_to_fidx[rf] == fidx
                    else:
                        rf_to_fidx[rf] = fidx
                    slot_by_ej[(e, j)] = rf

                dated_by_e[e][2 * j + int(triple)] = pack_dated_word(p_dates)
                blocks_list.append(pack_blocks_list(rates))
                guards_list.append(guard[0] + 256 * guard[1])
                fidx_list.append(fidx)

                # Track winning marked patterns for donorScaleQ
                for t in range(j + 1, 36):
                    c = cov[t]
                    code, row, transforms = expansions[c]
                    Y = (
                        max(32, p_dates[t]),
                        max(32, p_dates[t + 1]),
                        *[
                            max(32, p_dates[t + 9 - ii], 0 if ii == 0 else p_dates[t + 10 - ii])
                            for ii in range(8)
                        ],
                    )
                    charges = Y[2:]
                    products = [prod(charges[a] for a in kk) for kk in code]
                    h = sum(products[ii] * v for ii, v in row) + (Y[0] + Y[1]) * early.prices.WEIGHT * early.prices.UNIT**3
                    shape = tuple(a * b for a, b in zip(early.prices.SHAPE, charges, strict=True))
                    best_f = 0
                    best_j = None
                    for jj, terms in transforms:
                        v = sum(products[ii] * d for ii, d in terms)
                        g = prod(shape[tt] for tt in jj)
                        vv = early.prices.ceildiv(v, g)
                        d_len = len(jj)
                        cand = early.prices.root(early.prices.ceildiv(vv * (1 << (45 * d_len)), h), d_len)
                        if cand > best_f:
                            best_f = cand
                            best_j = jj
                    if best_j is not None:
                        active_choices[c].add(tuple(best_j))

                # Compute budget delta unit
                val = H1.forward.advance(u, q, j, p_prev, e, (rates, guard, costs), front_tup)
                exact_num = ceil(val * denom)
                unit = (exact_num >> shift) + 2
                max_unit_bits = max(max_unit_bits, unit.bit_length())
                if middle:
                    mid_units.append(unit)
                    tot_mid += unit << shift
                else:
                    early_units.append(unit)
                    tot_early += unit << shift

            blocks_by_e[e] = blocks_list
            guards_by_e[e] = guards_list
            fidx_by_e[e] = fidx_list

        assert max_unit_bits <= 64, f"unit bits {max_unit_bits} > 64 for k={k}, q={q}"
        w = weights[u, q]
        sp = H1.spill(u, q, 34, 19)
        early_val = w * (Fraction(tot_early, denom) + sp)
        mid_val = w * Fraction(tot_mid, denom)
        print(
            f"[q={q}, k={k} (u={u})] max_unit_bits={max_unit_bits}, "
            f"early={float(early_val):.4f} (ceil={ceil(early_val)}), "
            f"mid={float(mid_val):.4f} (ceil={ceil(mid_val)})",
            flush=True,
        )
        cells[k] = {
            "u": u,
            "first": first,
            "min_triple": min_triple,
            "shift": shift,
            "unit_bits": max(40, max_unit_bits),
            "n_cases": n_cases,
            "dated_by_e": dated_by_e,
            "blocks_by_e": blocks_by_e,
            "guards_by_e": guards_by_e,
            "fidx_by_e": fidx_by_e,
            "slot_by_ej": slot_by_ej,
            "early_units": early_units,
            "mid_units": mid_units,
        }

    # Build sorted slots list and optimal 220-bit splits
    slots = [(r, first, rf_to_fidx[(r, first)]) for (r, first) in sorted(rf_to_fidx)]
    rf_to_slot = {(r, first): s for s, (r, first, _) in enumerate(slots)}
    rates_all = sorted({r for r, _, _ in slots})
    print(f"[q={q}] {len(rates_all)} distinct b=false rates, {len(slots)} slots, {len(front_words)} unique fronts", flush=True)

    # Compute main_h and extra_sum for each rate
    main_h_all: dict[int, list[list[int]]] = {}
    max_i = 1 + min(q, 33)
    for r in rates_all:
        out = RFS.partials(q, r)
        mh = [[0] * 21 for _ in range(8)]
        for i in range(max_i):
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

    menu_rows = S.menus(q)
    extra_sum_all: dict[int, list[list[int]]] = {}
    for r in rates_all:
        falling = [1]
        for j in range(6):
            falling.append(falling[-1] * max(0, r - j))
        raw_ex = [[[0] * 21 for _ in range(8)] for _ in range(6)]
        for (i, menu), cols in menu_rows:
            mx = [0] * (8 - i)
            for m, g, c in menu:
                tl = S.small(q, r, m, c, g, falling)
                if tl is not None:
                    for idx, v in enumerate(S.levels(i, tl)):
                        if v > mx[idx]:
                            mx[idx] = v
            for col, ww in cols.items():
                for l_idx, v in enumerate(mx):
                    if v:
                        raw_ex[i][i + l_idx][col] += ww * v
        es = [[0] * 21 for _ in range(8)]
        for i in range(6):
            den = S.FAR * S.NEAR * (S.T ** i)
            for h in range(i, 8):
                for c in range(21):
                    val = raw_ex[i][h][c]
                    if val:
                        es[h][c] += S.ceildiv(val, den)
        extra_sum_all[r] = es

    lane_mask = (1 << 225) - 1
    slot_splits: list[list[list[tuple[int, int]]]] = []
    total_splits = 0
    for r, first, fidx in slots:
        mh = main_h_all[r]
        es = extra_sum_all[r]
        fw = front_words[fidx]
        per_z: list[list[tuple[int, int]]] = []
        for z in range(7):
            M = [sum(mh[h][7 * f + z] for f in range(first, 3)) for h in range(8)]
            E = [sum(es[h][7 * f + z] for f in range(first, 3)) for h in range(8)]
            target = (fw >> (225 * z)) & lane_mask
            assert target == max(M[h] + E[h] for h in range(8))
            todo = set(range(8))
            cuts: list[tuple[int, int]] = []
            while todo:
                pivot = min(todo, key=lambda h: (target - E[h], h))
                cut = target - E[pivot]
                assert 0 <= cut < (1 << 224)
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

    print(f"[q={q}] total greedy 220-bit splits = {total_splits}", flush=True)
    return {
        "q": q,
        "caps": caps,
        "cov": cov,
        "thresholds": thresholds,
        "col_idx": col_idx,
        "active_choices": {c: sorted(list(j) for j in active_choices[c]) for c in thresholds},
        "front_words": front_words,
        "slots": slots,
        "rf_to_slot": rf_to_slot,
        "rates_all": rates_all,
        "slot_splits": slot_splits,
        "total_splits": total_splits,
        "cells": cells,
    }


def render_words_lean(data: dict) -> str:
    q = data["q"]
    thrs = data["thresholds"]
    col_idx = data["col_idx"]
    choices = data["active_choices"]
    thr_list = ", ".join(str(t) for t in thrs)
    word_defs = "\n".join(
        f"theorem words{t} : Sieve.Later.Words.complete TK {q} {t} = true := by decide +kernel"
        for t in thrs
    )
    word_names = ", ".join(f"words{t}" for t in thrs)
    choices_str = ",\n   ".join(
        f"({t}, [{', '.join('[' + ', '.join(str(x) for x in j) + ']' for j in choices[t])}])"
        for t in thrs
    )
    return f"""import Uniform2752LargeFirstBook{q}
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandPolyCover
import Uniform2752InteriorBandWaveCoverage
import Alias29WaveNumbers
import Uniform2752S1bCheck

/-! Generated by `generators/s1b_load_group_2752.py` for load `q = {q}`.
Word completeness, wave validity, and `eval%` polynomial tables shared across widths `k = 0, 1, 2`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
open Finset Contacts Contacts.Sieve Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariffCheck (TK)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

def thresholds : List ℕ := [{thr_list}]

theorem threshold_dates : (List.range 36).all (fun s =>
    thresholds.contains ((Wave.coverage {q} Wave.cap{q} Q{q}.u Q{q}.d).getD s 0)) = true := by
  decide +kernel

{word_defs}

theorem threshold_words : thresholds.all (Sieve.Later.Words.complete TK {q}) = true := by
  simp only [thresholds, List.all_cons, List.all_nil, {word_names}, Bool.and_self]

theorem words_complete (s : ℕ) (hs : s < 36) :
    Sieve.Later.Words.complete TK {q}
      ((Wave.coverage {q} Wave.cap{q} Q{q}.u Q{q}.d).getD s 0) = true := by
  apply List.all_eq_true.mp threshold_words
  exact List.contains_iff_mem.mp (List.all_eq_true.mp threshold_dates s (List.mem_range.mpr hs))

theorem wave_valid : Wave.valid {q} Wave.cap{q} := Wave.valid{q}

theorem cyclic_book : Wave.Cyclic.Book {q} Wave.cap{q} Q{q}.u Q{q}.d :=
  Wave.Cyclic.witnessed Q{q}.scans_ok

def colIndex : List Nat := [{', '.join(str(i) for i in col_idx)}]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def columns : List (List (List Nat × Nat)) := eval%
  [{thr_list}].map (Codec.laterRowQ {q})

private def choices : List (Nat × List (List Nat)) :=
  [{choices_str}]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def marked : List (List (List Nat × List (List Nat × Nat))) := eval%
  choices.map fun p => p.2.map fun j => (j, Codec.priceRowQ {q} p.1 j)

#print axioms words_complete
#print axioms wave_valid
#print axioms cyclic_book
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
"""


def render_seltab_lean(q: int, thr: int) -> str:
    return f"""import Uniform2752RetainedSelectionCheck
import Mathlib.Tactic.Eval

/-! Generated by `generators/s1b_load_group_2752.py` for load `q = {q}`, threshold `{thr}`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
open Uniform2752InteriorBandTariffCheck (TK)
open Retained.Recorded.SelCheck
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

def computeTab{thr} : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK {q} {thr})

def tab{thr} : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab{thr}

theorem small{thr} : small (Uniform2752InteriorBandTariff.polynomial TK {q} {thr}) = true := by decide +kernel

theorem table{thr} : table (Uniform2752InteriorBandTariff.polynomial TK {q} {thr}) = tab{thr} := by decide +kernel

#print axioms small{thr}
#print axioms table{thr}
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
"""


def render_seltabs_lean(data: dict) -> str:
    q = data["q"]
    thrs = data["thresholds"]
    cov = data["cov"]
    imps = "\n".join(f"import Uniform2752S1bQ{q}SelTab{t}" for t in thrs)
    cov_str = ", ".join(str(c) for c in cov)
    # Build tabOf as match on cov[s]
    tab_cases = []
    for s, c in enumerate(cov):
        tab_cases.append(f"if s = {s} then tab{c}")
    tab_body = " else ".join(tab_cases) + f" else tab{thrs[0]}"
    algs = " | ".join(f"exact ⟨table{t}, small{t}⟩" for t in thrs)
    return f"""import Uniform2752LargeFirstBook{q}
import Alias29WaveNumbers
{imps}

/-! Generated by `generators/s1b_load_group_2752.py` for load `q = {q}`.
Selection tables shared across widths `k = 0, 1, 2`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
open Contacts Contacts.Sieve Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariffCheck (TK)
open Retained.Recorded.SelCheck
set_option autoImplicit false
set_option Elab.async false

theorem coverage_eq : Wave.coverage {q} Wave.cap{q} Q{q}.u Q{q}.d =
    [{cov_str}] := by
  decide +kernel

def tabOf (s : ℕ) : List (List ℕ × List (ℕ × List ℕ)) :=
  {tab_body}

theorem tabOf_spec (s : ℕ) (hs : s < 36) :
    table (FirstCover.Refresh.termList TK {q} Wave.cap{q} Q{q}.u Q{q}.d s) = tabOf s ∧
      small (FirstCover.Refresh.termList TK {q} Wave.cap{q} Q{q}.u Q{q}.d s) = true := by
  unfold FirstCover.Refresh.termList
  rw [coverage_eq]
  interval_cases s
  all_goals first | {algs}

#print axioms tabOf_spec
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
"""


def render_menu_shard_lean(q: int, shard_idx: int, c0: int, length: int, caps: list[int]) -> str:
    caps_str = ", ".join(str(x) for x in caps)
    return f"""import Uniform2752S1bCheck

/-! Generated by `generators/s1b_load_group_2752.py` for load `q = {q}`, menu shard `{shard_idx}`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
open Uniform2752FrontMenu Uniform2752RetainedFrontMenuBridge
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.CheckFront
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def capsQ{q}_{shard_idx} : List Nat := [{caps_str}]

open FastLit in
noncomputable def menuShard{shard_idx} : List (List (List Row)) := eval%
  computeMenuShardQ capsQ{q}_{shard_idx} {c0} {length}

theorem menuShard{shard_idx}_eq :
    computeMenuShardQ capsQ{q}_{shard_idx} {c0} {length} = menuShard{shard_idx} := by
  decide +kernel

#print axioms menuShard{shard_idx}_eq
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
"""


def render_rate_check_lean(data: dict, shard_ranges: list[tuple[int, int]]) -> str:
    q = data["q"]
    caps_str = ", ".join(str(x) for x in data["caps"])
    imps = "\n".join(f"import Uniform2752S1bQ{q}MenuShard{i}" for i in range(len(shard_ranges)))
    concat = " ++ ".join(f"menuShard{i}" for i in range(len(shard_ranges)))
    eqs = ", ".join(f"← menuShard{i}_eq" for i in range(len(shard_ranges)))
    return f"""import Uniform2752S1bCheck
import Uniform2752LargeFirstBook{q}
{imps}

/-! Generated by `generators/s1b_load_group_2752.py` for load `q = {q}`.
Combines the 5 `eval%` menu shards into the 21-column `menuTable` for `q = {q}`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
open Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveUpperRef
open Uniform2752FrontMenu Uniform2752FrontBuckets
open Uniform2752RetainedFrontMenuBridge
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.CheckFront
set_option autoImplicit false
set_option Elab.async false

def capsQ : List Nat := [{caps_str}]

theorem caps_K : capsOf {q} Contacts.Sieve.Small.FirstBooks.Q{q}.K = capsQ := by decide +kernel

noncomputable def menuTable : List (List (List Row)) :=
  {concat}

theorem menuTable_eq : menuTable = computeMenuShardQ capsQ 0 21 := by
  unfold menuTable
  rw [{eqs}]
  rfl

theorem menuTable_cell (col m : Nat) (hcol : col < 21) (hm : m < 6) :
    (menuTable.getD col []).getD m [] =
      routedMenu capsQ m 14 ((stream col).map (tag keyCode)) := by
  rw [menuTable_eq]
  unfold computeMenuShardQ computeMenuColQ
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by omega : col < 21),
    Nat.zero_add, Option.map_some, Option.getD_some, List.getElem?_range hm]
  rfl

#print axioms caps_K
#print axioms menuTable_cell
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
"""


def render_front_splits_lean(data: dict) -> str:
    q = data["q"]
    slot_splits = data["slot_splits"]
    n_slots = len(slot_splits)
    total_splits = data["total_splits"]
    front_words = data["front_words"]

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

    assert shift == n_slots * 7 * 2 and len(raw_bytes) == total_splits * 28
    encoded = IS.encode(bytes(raw_bytes))
    assert '"' not in encoded and "\\" not in encoded and "\n" not in encoded

    # Round-trip check
    raw_dec = IS.decode(encoded)
    assert raw_dec == bytes(raw_bytes)

    front_defs = []
    for idx, fw in enumerate(front_words):
        enc = encode_front(fw)
        front_defs.append(f"def front{idx} : Nat := eval% Codec.readFront 0x{enc:x}")
    fronts_block = "\n".join(front_defs)

    return f"""import ImageStreamCodec2752
import Uniform2752S1bCheck

/-! Generated by `generators/s1b_load_group_2752.py` for load `q = {q}`.
Unpacks {total_splits} optimal 220-bit `(mask, cut)` splits across {n_slots} queried `b = false`
front slots and {len(front_words)} deduplicated front words shared across widths `k = 0, 1, 2`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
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
  unpackAll {n_slots} splitCounts (Alias29.Streams.decode splitStream (List.replicate {total_splits} 28))

{fronts_block}

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
"""


def render_front_rates_lean(data: dict, shard_idx: int, rates_slice: list[int]) -> str:
    q = data["q"]
    slots = data["slots"]
    lines = [
        f"import Uniform2752S1bQ{q}RateCheck",
        f"import Uniform2752S1bQ{q}FrontSplits",
        "",
        f"/-! Generated by `generators/s1b_load_group_2752.py` for load `q = {q}`, rate shard {shard_idx}: rates {rates_slice}. -/",
        f"namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.CheckFront",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000",
        "",
    ]
    prints = []
    for r in rates_slice:
        r_slots = [(s, first, fidx) for s, (sr, first, fidx) in enumerate(slots) if sr == r]
        ms = ", ".join(f"({s}, {first})" for s, first, _ in r_slots)
        es = ", ".join(f"({s}, {first}, front{fidx})" for s, first, fidx in r_slots)
        lines.append(f"def mSlots{r} : List (Nat × Nat) := [{ms}]")
        lines.append(f"def eSlots{r} : List (Nat × Nat × Nat) := [{es}]")
        lines.append(f"theorem safe_{r} : safeRateQ {q} {r} capsQ = true := by decide +kernel")
        lines.append(f"theorem main_{r} : checkMainSlotsQ slotSplits (finalWordQ {q} {r} capsQ) mSlots{r} = true := by decide +kernel")
        lines.append(f"theorem extra_{r} : checkExtraSlotsQ slotSplits (extraMatQ {q} {r} menuTable) eSlots{r} = true := by decide +kernel")
        lines.append("")
        prints.extend([f"#print axioms safe_{r}", f"#print axioms main_{r}", f"#print axioms extra_{r}"])
    lines.extend(prints)
    lines.append(f"end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}")
    return "\n".join(lines) + "\n"


def render_dated_lean(q: int, k: int, cell: dict) -> str:
    dated_by_e = cell["dated_by_e"]
    lines = [
        "import Uniform2752S1bCheck",
        "",
        f"/-! Generated by `generators/s1b_load_group_2752.py` for `(k = {k}, q = {q})` dated rows. -/",
        f"namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Codec",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxRecDepth 12000",
        "set_option maxHeartbeats 4000000",
        "",
    ]
    prev = [0] * 72
    last = "(List.replicate 72 0)"
    for e in ENDPOINTS:
        a = dated_by_e[e]
        codes = [encode_date(x, y) for x, y in zip(a, prev)]
        assert [decode_date(c, y) for c, y in zip(codes, prev)] == a
        codes_str = ",".join(hex(c) for c in codes)
        lines.append(f"private def prices{e} : List Nat := eval% List.zipWith decodeDate [{codes_str}] {last}")
        lines.append(f"def datedRow{e} (j : Nat) (b : Bool) : Nat := prices{e}.getD (2 * j + b.toNat) 0")
        lines.append("")
        last = f"prices{e}"
        prev = a

    dispatch = " else\n  ".join(f"if e = {e} then datedRow{e} j b" for e in ENDPOINTS) + " else 0"
    lines.append("def datedRow (e j : Nat) (b : Bool) : Nat :=")
    lines.append(f"  {dispatch}")
    lines.append("")
    lines.append("def dated (e j : Nat) (b : Bool) (s : Nat) : Nat :=")
    lines.append("  (datedRow e j b >>> (16 * s)) % 65536")
    lines.append("")
    lines.append(f"end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}")
    return "\n".join(lines) + "\n"


def render_arith_lean(q: int, k: int, cell: dict) -> str:
    min_triple = cell["min_triple"]
    n_cases = cell["n_cases"]
    blocks_by_e = cell["blocks_by_e"]
    guards_by_e = cell["guards_by_e"]
    fidx_by_e = cell["fidx_by_e"]

    dict_ids: dict[int, int] = {}
    header_words: list[int] = []
    for e in ENDPOINTS:
        for i in range(n_cases):
            g = guards_by_e[e][i]
            h = g
            for z_idx, bw in enumerate(blocks_by_e[e][i]):
                code = dict_ids.setdefault(bw, len(dict_ids))
                assert code < 2048, f"block dict overflow: {code}"
                h += code << (16 + 11 * z_idx)
            header_words.append(h)

    dict_packed = sum(bw << (32 * idx) for bw, idx in dict_ids.items())
    headers_packed = sum(h << (126 * idx) for idx, h in enumerate(header_words))

    lines = [
        f"import Uniform2752S1bQ{q}Words",
        f"import Uniform2752S1bQ{q}FrontSplits",
        f"import Uniform2752S1bK{k}Q{q}Dated",
        "",
        f"/-! Generated by `generators/s1b_load_group_2752.py` for `(k = {k}, q = {q})` rates. -/",
        f"namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Codec",
        f"open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxRecDepth 100000",
        "",
        f"private def blockDict : Nat := 0x{dict_packed:x}",
        f"private def headersData : Nat := 0x{headers_packed:x}",
        "",
    ]
    for e in ENDPOINTS:
        fronts_str = ", ".join(f"front{fi}" for fi in fidx_by_e[e])
        lines.append("set_option maxHeartbeats 0 in")
        lines.append(f"private def entries{e} : List (Nat × Nat × Nat) := eval% readRawListQ columns colIndex dated blockDict headersData {min_triple} {e}")
        lines.append(f"def rates{e} (j : Nat) (b : Bool) : Raw :=")
        lines.append(f"  let i := caseIdx {min_triple} j b")
        lines.append(f"  let x := entries{e}.getD i (0, 0, 0)")
        lines.append(f"  ⟨x.1, x.2.1, x.2.2, [{fronts_str}].getD i 0⟩")
        lines.append("")

    dispatch = " else\n  ".join(f"if e = {e} then rates{e} j b" for e in ENDPOINTS) + f" else rates33 j b"
    lines.append("def rates (e j : Nat) (b : Bool) : Raw :=")
    lines.append(f"  {dispatch}")
    lines.append("")
    lines.append(f"end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}")
    return "\n".join(lines) + "\n"


def render_donor_lean(q: int, k: int, cell: dict) -> str:
    min_triple = cell["min_triple"]
    lines = [
        f"import Uniform2752S1bK{k}Q{q}Arith",
        "",
        f"/-! Generated by `generators/s1b_load_group_2752.py` for `(k = {k}, q = {q})` donor rows. -/",
        f"namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b",
        "open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Codec",
        f"open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxRecDepth 100000",
        "",
        "private def donors (e : Nat) : List Nat :=",
        "  (List.range 72).map fun i =>",
        "    let j := i / 2",
        "    let b := decide (i % 2 = 1)",
        f"    donorWordQ columns marked colIndex {min_triple} (dated e j b) (rates e j b).prices e j b",
        "",
    ]
    for e in ENDPOINTS:
        lines.append("set_option maxHeartbeats 0 in")
        lines.append(f"private def words{e} : List Nat := eval% donors {e}")
        lines.append(f"def donorRow{e} (j : Nat) (b : Bool) : Nat := words{e}.getD (2 * j + b.toNat) 0")
    lines.append("")
    dispatch = " else\n  ".join(f"if e = {e} then donorRow{e} j b" for e in ENDPOINTS) + " else 0"
    lines.append("def donorRow (e j : Nat) (b : Bool) : Nat :=")
    lines.append(f"  {dispatch}")
    lines.append("")
    lines.append("def cellData : CellData := ⟨datedRow, rates, donorRow⟩")
    lines.append("")
    lines.append(f"end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}")
    return "\n".join(lines) + "\n"


def render_budget_lean(q: int, k: int, cell: dict) -> str:
    min_triple = cell["min_triple"]
    shift = cell["shift"]
    n_early_per_e = min_triple + 2 * (26 - min_triple)
    n_mid_per_e = 20
    early_units = cell["early_units"]
    mid_units = cell["mid_units"]
    assert len(early_units) == 8 * n_early_per_e
    assert len(mid_units) == 8 * n_mid_per_e

    early_packed = sum(u << (40 * i) for i, u in enumerate(early_units))
    mid_packed = sum(u << (40 * i) for i, u in enumerate(mid_units))

    bucket_defs = []
    for e in ENDPOINTS:
        bucket_defs.append(f"""set_option maxHeartbeats 200000000 in
theorem bucket{e} (j : ℕ) (hj : j < 36) (b : Bool) (hb : FirstCover.supported {k} j b) :
    Certified {e} j b := by
  have block : DateBlock {e} 0 36 := by
    apply nineBlocks <;> decide +kernel
  exact block j (Nat.zero_le _) hj b hb
""")
    buckets_str = "\n".join(bucket_defs)
    rcases_str = "\n".join(f"  · exact bucket{e} j hj b hb" for e in ENDPOINTS)

    return f"""import Uniform2752S1bK{k}Q{q}Donor

/-! Generated by `generators/s1b_load_group_2752.py` for `(k = {k}, q = {q})` budget & side checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}
open Finset FirstCover Contacts MiddleBand
open FirstCover.Rank.Packed FirstCover.Rank.Packed.S1b
open Retained.Compact
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1400

private def readAmountsEarly (data : Nat) : List Item :=
  (List.range (8 * {n_early_per_e})).map fun i =>
    let r := i % {n_early_per_e}
    let j := if r < {min_triple} then r else {min_triple} + (r - {min_triple}) / 2
    let b := decide ({min_triple} ≤ r ∧ (r - {min_triple}) % 2 = 1)
    ⟨[1, 2, 3, 5, 8, 13, 20, 33].getD (i / {n_early_per_e}) 0, j, b,
      ((data >>> (40 * i)) % 2 ^ 40) <<< {shift}⟩

private def readAmountsMid (data : Nat) : List Item :=
  (List.range (8 * 20)).map fun i =>
    let r := i % 20
    let t := r + 52
    ⟨[1, 2, 3, 5, 8, 13, 20, 33].getD (i / 20) 0, t / 2, decide (t % 2 = 1),
      ((data >>> (40 * i)) % 2 ^ 40) <<< {shift}⟩

def early : List Item := readAmountsEarly 0x{early_packed:x}

def middle : List Item := readAmountsMid 0x{mid_packed:x}

theorem early_cap :
    W {k} {q} * ((total early : ℚ) / denom {k} {q} + spillS (Event.width {k}) {q}) ≤
      firstPrice {k} {q} := by
  decide +kernel

theorem middle_cap :
    W {k} {q} * ((total middle : ℚ) / denom {k} {q}) ≤ midPrice {k} {q} := by
  decide +kernel

def budget (j : ℕ) : List Item := if j < 26 then early else middle

def Certified (e j : ℕ) (b : Bool) : Prop :=
  let a := rates e j b
  a.Valid ∧ sharedQuoteK {k} {q} a j true e ≤ units e j b (budget j) +
    if e = 1 then 0 else sharedQuoteK {k} {q} a j false (past (fourth {k} {q}) e)

def DateBlock (e lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → ∀ b, FirstCover.supported {k} j b → Certified e j b

private theorem joinDates {{e lo m hi : ℕ}} (a : DateBlock e lo m) (b : DateBlock e m hi) :
    DateBlock e lo hi := by
  intro j hlo hhi fl ok
  by_cases hm : j < m
  · exact a j hlo hm fl ok
  · exact b j (not_lt.mp hm) hhi fl ok

private theorem block4 {{e j : ℕ}}
    (h0 : ∀ b, FirstCover.supported {k} j b → Certified e j b)
    (h1 : ∀ b, FirstCover.supported {k} (j + 1) b → Certified e (j + 1) b)
    (h2 : ∀ b, FirstCover.supported {k} (j + 2) b → Certified e (j + 2) b)
    (h3 : ∀ b, FirstCover.supported {k} (j + 3) b → Certified e (j + 3) b) :
    DateBlock e j (j + 4) := by
  intro t hlo hhi fl ok
  have hcases : t = j ∨ t = j + 1 ∨ t = j + 2 ∨ t = j + 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact h0 fl ok
  · exact h1 fl ok
  · exact h2 fl ok
  · exact h3 fl ok

private def okDate (e j : ℕ) : Bool :=
  [false, true].all fun b =>
    (b && decide (j < {min_triple})) ||
    (decide ((rates e j b).Valid) &&
      decide (sharedQuoteK {k} {q} (rates e j b) j true e ≤ units e j b (budget j) +
        if e = 1 then 0 else sharedQuoteK {k} {q} (rates e j b) j false (past (fourth {k} {q}) e)))

private theorem of_okDate {{e j : ℕ}} (h : okDate e j = true) :
    ∀ b, FirstCover.supported {k} j b → Certified e j b := by
  unfold okDate at h
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  intro b hb
  have hb' : (b && decide (j < {min_triple})) = false := by
    unfold FirstCover.supported at hb
    cases b <;> simp_all <;> omega
  cases b
  · simpa [Certified, hb'] using h.1
  · simpa [Certified, hb'] using h.2

private def ok4 (e j : ℕ) : Bool :=
  okDate e j && okDate e (j + 1) && okDate e (j + 2) && okDate e (j + 3)

private theorem of_ok4 {{e j : ℕ}} (h : ok4 e j = true) : DateBlock e j (j + 4) := by
  unfold ok4 at h
  simp only [Bool.and_eq_true] at h
  exact block4 (of_okDate h.1.1.1) (of_okDate h.1.1.2) (of_okDate h.1.2) (of_okDate h.2)

private theorem nineBlocks {{e : ℕ}}
    (b0 : ok4 e 0 = true) (b1 : ok4 e 4 = true) (b2 : ok4 e 8 = true)
    (b3 : ok4 e 12 = true) (b4 : ok4 e 16 = true) (b5 : ok4 e 20 = true)
    (b6 : ok4 e 24 = true) (b7 : ok4 e 28 = true) (b8 : ok4 e 32 = true) :
    DateBlock e 0 36 :=
  joinDates (joinDates (joinDates (of_ok4 b0) (of_ok4 b1)) (joinDates (of_ok4 b2) (of_ok4 b3)))
    (joinDates (joinDates (of_ok4 b4) (of_ok4 b5))
      (joinDates (of_ok4 b6) (joinDates (of_ok4 b7) (of_ok4 b8))))

{buckets_str}
theorem budget_all (e : ℕ) (he : e ∈ MiddleBand.endpoints false (fourth {k} {q}))
    (j : ℕ) (hj : j < 36) (b : Bool) (hb : FirstCover.supported {k} j b) :
    Certified e j b := by
  have h : e ∈ ({{1, 2, 3, 5, 8, 13, 20, 33}} : Finset ℕ) :=
    (show MiddleBand.endpoints false (fourth {k} {q}) = ({{1, 2, 3, 5, 8, 13, 20, 33}} : Finset ℕ)
      by decide +kernel) ▸ he
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
{rcases_str}

private def sideAllOk : Bool :=
  ([1, 2, 3, 5, 8, 13, 20, 33] : List ℕ).all fun e =>
    (List.range 36).all fun j =>
      [false, true].all fun b =>
        (b && decide (j < {min_triple})) || cellData.sideCheck e j b

private theorem sideAll_ok : sideAllOk = true := by decide +kernel

theorem side_all (e : ℕ) (he : e ∈ MiddleBand.endpoints false (fourth {k} {q}))
    (j : ℕ) (hj : j < 36) (b : Bool) (hb : FirstCover.supported {k} j b) :
    cellData.sideCheck e j b = true := by
  have hm : e ∈ ([1, 2, 3, 5, 8, 13, 20, 33] : List ℕ) := by
    have h : e ∈ ({{1, 2, 3, 5, 8, 13, 20, 33}} : Finset ℕ) :=
      (show MiddleBand.endpoints false (fourth {k} {q}) = ({{1, 2, 3, 5, 8, 13, 20, 33}} : Finset ℕ)
        by decide +kernel) ▸ he
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h1 := List.all_eq_true.mp sideAll_ok e hm
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h2
  have hb' : (b && decide (j < {min_triple})) = false := by
    unfold FirstCover.supported at hb
    cases b <;> simp_all <;> omega
  cases b
  · simpa [hb'] using h2.1
  · simpa [hb'] using h2.2

#print axioms early_cap
#print axioms middle_cap
#print axioms budget_all
#print axioms side_all
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}
"""


def render_selrows_lean(q: int, k: int) -> str:
    row_defs = "\n".join(
        f"theorem rows{e} : CheckSel.rowsOk {k} cellData Q{q}.tabOf {e} (List.range 36) = true := by decide +kernel"
        for e in ENDPOINTS
    )
    rcases = "\n".join(
        f"  · exact CheckSel.selection_of_rows Q{q}.tabOf_spec rows{e} hj' hb hjs hs"
        for e in ENDPOINTS
    )
    return f"""import Uniform2752S1bQ{q}SelTabs
import Uniform2752S1bK{k}Q{q}Donor

/-! Generated by `generators/s1b_load_group_2752.py` for `(k = {k}, q = {q})` selection checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}
open Finset FirstCover Contacts Contacts.Sieve.Small.FirstBooks
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000

{row_defs}

theorem selection_all (e : ℕ) (he : e ∈ MiddleBand.endpoints false (fourth {k} {q}))
    (j : ℕ) (hj : j < 36) (b : Bool) (hb : FirstCover.supported {k} j b)
    (s : ℕ) (hjs : j < s) (hs : s < 36) :
    cellData.Selection {q} Wave.cap{q} Q{q}.u Q{q}.d e j b s := by
  have h : e ∈ ({{1, 2, 3, 5, 8, 13, 20, 33}} : Finset ℕ) :=
    (show MiddleBand.endpoints false (fourth {k} {q}) = ({{1, 2, 3, 5, 8, 13, 20, 33}} : Finset ℕ)
      by decide +kernel) ▸ he
  have hj' := List.mem_range.mpr hj
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
{rcases}

#print axioms selection_all
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}
"""


def render_transrows_lean(q: int, k: int) -> str:
    row_defs = "\n".join(
        f"theorem triples{e} : CheckTrans.triplesOk {k} {q} cellData {e} (List.range 36) = true := by decide +kernel"
        for e in ENDPOINTS
    )
    rcases = "\n".join(
        f"  · exact CheckTrans.spec_of_triples triples{e} hj' hb"
        for e in ENDPOINTS
    )
    return f"""import Uniform2752S1bK{k}Q{q}Donor

/-! Generated by `generators/s1b_load_group_2752.py` for `(k = {k}, q = {q})` transport checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}
open Finset FirstCover
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000

{row_defs}

theorem transport_all (e : ℕ) (he : e ∈ MiddleBand.endpoints false (fourth {k} {q}))
    (j : ℕ) (hj : j < 36) (b : Bool) (hb : FirstCover.supported {k} j b) :
    cellData.TransportSpec {k} {q} e j b := by
  have h : e ∈ ({{1, 2, 3, 5, 8, 13, 20, 33}} : Finset ℕ) :=
    (show MiddleBand.endpoints false (fourth {k} {q}) = ({{1, 2, 3, 5, 8, 13, 20, 33}} : Finset ℕ)
      by decide +kernel) ▸ he
  have hj' := List.mem_range.mpr hj
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
{rcases}

#print axioms transport_all
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}
"""


def render_tables_lean(data: dict, k: int, n_rate_shards: int) -> str:
    q = data["q"]
    cell = data["cells"][k]
    min_triple = cell["min_triple"]
    slots = data["slots"]
    rf_to_slot = data["rf_to_slot"]
    slot_by_ej = cell["slot_by_ej"]

    rate_imps = "\n".join(f"import Uniform2752S1bQ{q}FrontRates{i}" for i in range(n_rate_shards))
    # Map each (e, j) to its slot index in Q{q}.slots
    slot_table_entries = ",\n    ".join(
        f"({r}, {first}, Q{q}.front{fidx})" for r, first, fidx in slots
    )
    slot_of_ej_rows = []
    for e in ENDPOINTS:
        row = ", ".join(str(rf_to_slot[slot_by_ej[(e, j)]]) for j in range(36))
        slot_of_ej_rows.append(f"[{row}]")
    slot_of_ej_str = ",\n    ".join(slot_of_ej_rows)

    slot_cases = []
    for s, (r, first, fidx) in enumerate(slots):
        slot_cases.append(
            f"    exact CheckFront.rate_slot_boundQ {q} {r} Q{q}.capsQ Q{q}.menuTable Q{q}.slotSplits Q{q}.menuTable_cell Q{q}.safe_{r} Q{q}.mSlots{r} Q{q}.main_{r} Q{q}.eSlots{r} Q{q}.extra_{r} {s} {first} Q{q}.front{fidx} (by decide) (by decide) (by omega) Contacts.Sieve.Small.FirstBooks.Q{q}.K Q{q}.caps_K z hz"
        )
    slot_cases_str = "\n  · ".join(slot_cases)

    return f"""import Uniform2752S1bK{k}Q{q}Budget
import Uniform2752S1bK{k}Q{q}SelRows
import Uniform2752S1bK{k}Q{q}TransRows
{rate_imps}

/-! Generated by `generators/s1b_load_group_2752.py` for `(k = {k}, q = {q})` final row bounds. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}
open Finset Contacts Batch MiddleBand FirstCover
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open Uniform2752InteriorBandSieveUpperRef
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private def endpointsList : List Nat := [1, 2, 3, 5, 8, 13, 20, 33]

private def checkTrueCases : Bool :=
  endpointsList.all fun e =>
    (List.range 36).all fun j =>
      !(decide ({min_triple} ≤ j)) ||
        (List.range 7).all fun z =>
          decide ((upperRef {q} (cellData.firstRate e j true) ({6 - k} - j) true (fun _ => 0)).getD z 0 ≤
            FirstCover.Rank.Packed.Raw.read (rates e j true).fronts 225 z)

private theorem true_cases_ok : checkTrueCases = true := by decide +kernel

private def slotTable : List (Nat × Nat × Nat) :=
  [
    {slot_table_entries}
  ]

private def slotOfEJ : List (List Nat) :=
  [
    {slot_of_ej_str}
  ]

private def checkFalseMap : Bool :=
  (List.range 8).all fun ei =>
    let e := endpointsList.getD ei 0
    (List.range 36).all fun j =>
      let s := (slotOfEJ.getD ei []).getD j 0
      let entry := slotTable.getD s (0, 0, 0)
      decide (s < {len(slots)}) &&
      decide (entry.1 = cellData.firstRate e j false) &&
      decide (entry.2.1 = min ({6 - k} - j) 2) &&
      decide (entry.2.2 = (rates e j false).fronts)

private theorem false_map_ok : checkFalseMap = true := by decide +kernel

private theorem slot_bound (s : Nat) (hs : s < {len(slots)}) (z : Nat) (hz : z < 7) :
    let entry := slotTable.getD s (0, 0, 0)
    ((sieveRef {q} entry.1 Contacts.Sieve.Small.FirstBooks.Q{q}.K).getD entry.2.1 []).getD z 0 ≤
      FirstCover.Rank.Packed.Raw.read entry.2.2 225 z := by
  interval_cases s
  · {slot_cases_str}

theorem front_all (e : ℕ) (he : e ∈ MiddleBand.endpoints false (fourth {k} {q}))
    (j : ℕ) (hj : j < 36) (b : Bool) (hb : FirstCover.supported {k} j b) :
    cellData.frontCheck {k} {q} e j b := by
  have hm : e ∈ endpointsList := by
    have h : e ∈ ({{1, 2, 3, 5, 8, 13, 20, 33}} : Finset ℕ) :=
      (show MiddleBand.endpoints false (fourth {k} {q}) = ({{1, 2, 3, 5, 8, 13, 20, 33}} : Finset ℕ)
        by decide +kernel) ▸ he
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro i
  change (upperRef {q} (cellData.firstRate e j b) ({6 - k} - j) b
    Contacts.Sieve.Small.FirstBooks.Q{q}.K).getD i.val 0 ≤
    FirstCover.Rank.Packed.Raw.read (rates e j b).fronts 225 i.val
  cases b
  · have hei : ∃ ei < 8, endpointsList.getD ei 0 = e := by
      rcases List.mem_iff_getElem.mp hm with ⟨ei, hlt, rfl⟩
      exact ⟨ei, hlt, by simp [List.getD_eq_getElem?_getD, hlt]⟩
    obtain ⟨ei, hei8, rfl⟩ := hei
    have h1 := List.all_eq_true.mp false_map_ok ei (List.mem_range.mpr hei8)
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨⟨hs, hr⟩, hf⟩, hfw⟩ := h2
    have hsb := slot_bound ((slotOfEJ.getD ei []).getD j 0) hs i.val i.isLt
    dsimp only at hsb
    rw [hr, hf, hfw] at hsb
    simpa [upperRef] using hsb
  · have h1 := List.all_eq_true.mp true_cases_ok e hm
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
    have hjlo : {min_triple} ≤ j := by
      unfold FirstCover.supported at hb
      simp at hb; omega
    simp only [hjlo, decide_true, Bool.not_true, Bool.false_or] at h2
    have h3 := List.all_eq_true.mp h2 i.val (List.mem_range.mpr i.isLt)
    exact of_decide_eq_true h3

theorem tables_all :
    cellData.Tables {k} {q} Wave.cap{q} Contacts.Sieve.Small.FirstBooks.Q{q}.u
      Contacts.Sieve.Small.FirstBooks.Q{q}.d early middle where
  wave_valid := Q{q}.wave_valid
  cyclic_book := Q{q}.cyclic_book
  words := Q{q}.words_complete
  side := side_all
  front := front_all
  middle := selection_all
  transport := transport_all
  budget_early := fun e he j hj b hb => by
    have h := budget_all e he j (hj.trans (by decide)) b hb
    simpa [Certified, budget, hj] using h
  budget_middle := fun e he j hlo hhi b hb => by
    have h := budget_all e he j hhi b hb
    have hn : ¬ j < 26 := by omega
    simpa [Certified, budget, hn] using h
  early_cap := early_cap
  middle_cap := middle_cap

theorem first_retained :
    W {k} {q} * ((∑ j ∈ range 26, prob {q} (fun a r =>
      deepAt j {k} {q} a r ∧ MiddleBand.allowed (MiddleBand.physical {k} {q}) a r)) +
        spillS (Event.width {k}) {q}) ≤ firstPrice {k} {q} :=
  cellData.first_bound_of_tables (by decide) (by decide) tables_all

theorem middle_retained :
    W {k} {q} * (∑ j ∈ Ico 26 36, prob {q} (fun a r =>
      deepAt j {k} {q} a r ∧ MiddleBand.allowed (MiddleBand.physical {k} {q}) a r)) ≤
      midPrice {k} {q} :=
  cellData.middle_bound_of_tables (by decide) (by decide) tables_all

#print axioms front_all
#print axioms tables_all
#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.K{k}Q{q}
"""


def render_ready_lean(q: int) -> str:
    return f"""import Uniform2752S1bK0Q{q}Tables
import Uniform2752S1bK1Q{q}Tables
import Uniform2752S1bK2Q{q}Tables

/-! Load-group `q = {q}` end-to-end probe for `HeavyInputs.firstRetained` and
`HeavyInputs.middleRetained` across all three widths `k : Fin 3`, at their exact
`FinalAssembly2752.lean:39,43` types. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
open Finset Contacts Paths Batch MiddleBand
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem first_retained (k : Fin 3) :
    W k {q} * ((∑ j ∈ range 26, prob {q} (fun a r =>
      deepAt j k {q} a r ∧ MiddleBand.allowed (MiddleBand.physical k {q}) a r)) +
        spillS (Event.width k) {q}) ≤ firstPrice k {q} := by
  fin_cases k
  · exact K0Q{q}.first_retained
  · exact K1Q{q}.first_retained
  · exact K2Q{q}.first_retained

theorem middle_retained (k : Fin 3) :
    W k {q} * (∑ j ∈ Ico 26 36, prob {q} (fun a r =>
      deepAt j k {q} a r ∧ MiddleBand.allowed (MiddleBand.physical k {q}) a r)) ≤
      midPrice k {q} := by
  fin_cases k
  · exact K0Q{q}.middle_retained
  · exact K1Q{q}.middle_retained
  · exact K2Q{q}.middle_retained

#print axioms first_retained
#print axioms middle_retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Q{q}
"""


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--q", type=int, required=True)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    q = args.q
    assert 29 <= q <= 45

    data = collect_load_data(q)
    files: dict[str, str] = {}
    files[f"Uniform2752S1bQ{q}Words.lean"] = render_words_lean(data)
    for thr in data["thresholds"]:
        files[f"Uniform2752S1bQ{q}SelTab{thr}.lean"] = render_seltab_lean(q, thr)
    files[f"Uniform2752S1bQ{q}SelTabs.lean"] = render_seltabs_lean(data)

    shard_ranges = [(0, 1), (1, 1), (2, 2), (4, 3), (7, 14)]
    for i, (c0, ln) in enumerate(shard_ranges):
        files[f"Uniform2752S1bQ{q}MenuShard{i}.lean"] = render_menu_shard_lean(q, i, c0, ln, data["caps"])
    files[f"Uniform2752S1bQ{q}RateCheck.lean"] = render_rate_check_lean(data, shard_ranges)
    files[f"Uniform2752S1bQ{q}FrontSplits.lean"] = render_front_splits_lean(data)

    rates_all = data["rates_all"]
    shard_size = 4
    n_rate_shards = (len(rates_all) + shard_size - 1) // shard_size
    for i in range(n_rate_shards):
        sl = rates_all[i * shard_size : (i + 1) * shard_size]
        files[f"Uniform2752S1bQ{q}FrontRates{i}.lean"] = render_front_rates_lean(data, i, sl)

    for k, cell in sorted(data["cells"].items()):
        files[f"Uniform2752S1bK{k}Q{q}Dated.lean"] = render_dated_lean(q, k, cell)
        files[f"Uniform2752S1bK{k}Q{q}Arith.lean"] = render_arith_lean(q, k, cell)
        files[f"Uniform2752S1bK{k}Q{q}Donor.lean"] = render_donor_lean(q, k, cell)
        files[f"Uniform2752S1bK{k}Q{q}Budget.lean"] = render_budget_lean(q, k, cell)
        files[f"Uniform2752S1bK{k}Q{q}SelRows.lean"] = render_selrows_lean(q, k)
        files[f"Uniform2752S1bK{k}Q{q}TransRows.lean"] = render_transrows_lean(q, k)
        files[f"Uniform2752S1bK{k}Q{q}Tables.lean"] = render_tables_lean(data, k, n_rate_shards)

    if q != 29:
        files[f"Uniform2752S1bQ{q}Ready.lean"] = render_ready_lean(q)

    total_bytes = sum(len(v.encode("utf-8")) for v in files.values())
    print(f"[q={q}] generated {len(files)} Lean files, total {total_bytes:,} bytes", flush=True)
    if args.write:
        src_dir = REPO_ROOT / "src"
        for name, content in files.items():
            (src_dir / name).write_text(content, encoding="utf-8")
        print(f"[q={q}] wrote {len(files)} files to {src_dir}", flush=True)


if __name__ == "__main__":
    main()
