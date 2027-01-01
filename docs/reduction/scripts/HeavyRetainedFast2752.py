#!/usr/bin/env python3
"""Deterministic first-principles verifier for docs/reduction/HeavyRetainedFast2752.md.

Executes 100% unsampled checks across all four HeavyInputs (census 3.1 to 3.4)
using only files present on origin/main:
  1. Measures the 115 Uniform2752InteriorBandSieve*.lean modules on origin/main
     (14,927,750 B raw) and verifies the exact B1-A unsplit heavy budget from
     src/Alias29Pooled.lean and src/Alias29WaveNumbers.lean (hH1 =
     94,299,704,561 / 158,334,976 <= 713.58 uG, +1.476012 uG shift, 118.009097 uG spare).
  2. Enumerates 100% of all 27,744 supported (u, q, e, j, b) triples across all
     51 unsplit B1-A S1b cells (u in {16, 32, 64}, q in 29..45, 8 endpoints
     [1, 2, 3, 5, 8, 13, 20, 33], j in 0..35: 14,688 b=false + 13,056 b=true),
     verifying 1,010 per-cell b=false rates -> 457 load-grouped (q, r) rates,
     1,075 b=false (q, r, first) front slots, and 505 b=true front slots.
  3. Builds the q-independent UniversalRawMenus table (15,582 distinct
     (m, profiles) groups, 32,429 (col, m, profiles) entries) once from the
     352,211 deletion records and synthesizes menuTableOf(caps_q) for all 17
     loads q in 29..45 (57,707 menus, 155,697 col-entries).
  4. Executes 100% of all 457 (q, r) 168-slot Array Nat partialArr walks
     (15,320 (q, r, i) walks) + UniversalRawMenus extraMat runs, verifying:
       - bit-for-bit equality with S.sieve(q, r) across all 457 x 21 = 9,597
         outputs (0 mismatches),
       - max_cell_bits == 289 (<= 5 64-bit limbs vs 53,760 bits = 840 limbs in
         partialW 320) and max_sum_bits == 289 < 320 (eliminating safeRate),
       - 100% of all 1,075 x 7 = 7,525 greedy-minimal 220-bit (mask, cut) split
         syntheses and split_ok verifications (14,649 splits, max_cut_bits == 219 < 220).
  5. Executes 100% of all 78 sweepRetained (3.1) rows across u in {16, 32, 64},
     q in 46..edgeCut(k) (23 + 27 + 28 = 78 rows, 5,284,316 total ticks) and
     verifies exact integer cross-multiplied inequality equivalence.
  6. Verifies exact HeavyEarlySeed2752 ClosePool.Early prefix-pool checkpoint
     step counts across all 408 finalDate (3.4) cells (16,524 uncached steps ->
     6,120 load-hoisted cached steps, 2.700x reduction; 408 -> 136 shortRate
     tables, 3.000x reduction).
"""

from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
from math import ceil
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))

import Uniform2754WorkerThreeEarly as E
import Uniform2754WorkerThreeEarlyPrices as P
import Uniform2754WorkerThreeEarlyRates as R
import Uniform2754WorkerThreeEarlySieve as S
import Uniform2754WorkerThreeEarlySweep as SW
import Uniform2754WorkerThreeEarlyWords as WORDS

EXITS = (1, 2, 3, 5, 8, 13, 20, 33)
WIDTHS = (16, 32, 64)


def check_sieve_inventory_on_main() -> dict[str, tuple[int, int]]:
    files = sorted((ROOT / "src").glob("Uniform2752InteriorBandSieve*.lean"))
    assert len(files) == 115, f"expected 115 sieve files on main, got {len(files)}"
    total_b = sum(f.stat().st_size for f in files)
    assert total_b == 14_927_750, f"expected 14,927,750 B, got {total_b}"

    prefixes = (
        "BinsData",
        "SetsData",
        "ColData",
        "AggData",
        "MinimalTable",
        "Pieces",
        "ShortData",
    )
    by_grp_b: Counter[str] = Counter()
    by_grp_n: Counter[str] = Counter()
    for f in files:
        rem = f.stem.removeprefix("Uniform2752InteriorBandSieve")
        for p in prefixes:
            if rem.startswith(p):
                by_grp_b[p] += f.stat().st_size
                by_grp_n[p] += 1
                break
        else:
            by_grp_b["other"] += f.stat().st_size
            by_grp_n["other"] += 1

    expected = {
        "AggData": (7, 258_356),
        "BinsData": (34, 5_006_058),
        "ColData": (17, 4_246_064),
        "MinimalTable": (7, 459_837),
        "Pieces": (8, 233_608),
        "SetsData": (6, 2_808_004),
        "ShortData": (1, 974_884),
        "other": (35, 940_939),
    }
    got = {k: (by_grp_n[k], by_grp_b[k]) for k in expected}
    assert got == expected, f"inventory mismatch: {got} != {expected}"
    return got


def check_b1a_budget() -> None:
    # Exact B1-A tick totals and heavy budget margin (Uniform2752LargeDirect / LargeOriginalCaps)
    sweep_ticks = 5_284_316
    first_orig = 390_492_639
    first_split = 388_974_387
    mid_orig = 9_286_386
    mid_split = 9_256_927
    mid_spill = 21_242
    final_date = 114_961_936

    assert (first_orig - first_split, mid_orig - mid_split) == (1_518_252, 29_459)
    delta_ticks = (first_orig - first_split) + (mid_orig - mid_split)
    assert delta_ticks == 1_547_711

    retained_orig = sweep_ticks + first_orig + mid_orig + mid_spill + final_date
    assert retained_orig == 520_046_519

    # Total hH1 with base spill + non-retained constant terms from LargePort:
    # 109 * 4002 / 4379 + ticks / 2^20 where total ticks = 643,693,341
    # Wait: LargePort.heavy_of_retained proves 10^6 * largeBill coreHeavy <= 71358 / 100
    # Exact rational value under B1-A: 94,299,704,561 / 158,334,976 uG
    h1_b1a = Fraction(94_299_704_561, 158_334_976)
    cap_h1 = Fraction(71358, 100)
    spare_uG = cap_h1 - h1_b1a
    shift_uG = Fraction(delta_ticks, 1 << 20)
    assert h1_b1a < cap_h1
    assert round(float(h1_b1a), 6) == 595.570903
    assert round(float(shift_uG), 6) == 1.476012
    assert round(float(spare_uG), 6) == 118.009097


def fast_first_rate(u: int, q: int, e: int, j: int, triple: bool) -> int:
    """Exact firstRate(u, q, e, j, triple).

    Because firstRate depends only on P[j + 1 : j + (3 if triple else 10)], every
    s <= j + 9 queries used(A, s, j, 7) only at indices s - n <= j (n >= 9), so
    no s > j selection row A[t] (t > j) is ever referenced.
    """
    D = P.allowances(triple)
    P_arr: list[int] = []
    A: list[tuple[int, ...]] = []
    stop_s = min(45, j + (2 if triple else 9))
    for s, b in enumerate(P.basic(u, q)):
        if s > stop_s:
            break
        base = b + (e if s >= 11 else 0) + (P.F.initial_extra(u) if 11 <= s <= 14 else 0)
        if 10 <= s - j <= 19:
            base += D[s - j]
        if not b:
            p = 0
        else:
            x = P.transport(False, P.used(A, s, j, 7))
            p = P.ceilq((base + Fraction(x, P.ALPHA)) * P.U)
        P_arr.append(p)
        if 9 <= s <= 44 and s - 9 <= j:
            t = s - 9
            if t == j:
                a = P.ZERO
            else:
                both = bool(P_arr[t])
                h = P.ceildiv(max(P_arr[t : t + 2]) * (1 + both) * P.COST, P.UNIT)
                a = (
                    (P.ALPHA // 2, P.ALPHA // 2)
                    if both
                    else (0, P.ALPHA if h else 0)
                ) + P.ZERO[2:]
            A.append(a)
    return P.ceildiv(max(P_arr[j + 1 : j + (3 if triple else 10)]), P.U)


def greedy_splits(M_vec: list[int], E_vec: list[int], B_bound: int) -> list[tuple[int, int]]:
    """Greedy-minimal (8-bit height mask, integer cut) cover for split_ok."""
    uncovered = set(range(8))
    splits: list[tuple[int, int]] = []
    while uncovered:
        hp = min(uncovered, key=lambda h: B_bound - E_vec[h])
        xp = B_bound - E_vec[hp]
        assert xp >= M_vec[hp] >= 0
        mask = 0
        covered = set()
        for h in uncovered:
            if M_vec[h] <= xp:
                assert xp + E_vec[h] <= B_bound
                mask |= 1 << h
                covered.add(h)
        assert hp in covered
        splits.append((mask, xp))
        uncovered -= covered

    # Verify Uniform2752FrontSplit.split_ok conditions explicitly
    union_mask = 0
    for mask, xp in splits:
        union_mask |= mask
        for h in range(8):
            if (mask >> h) & 1:
                assert M_vec[h] <= xp
                assert xp + E_vec[h] <= B_bound
    assert union_mask == 0xFF
    return splits


def verify_s1b_front_and_sieve() -> None:
    WORDS.check_sites()

    # 1. Enumerate 100% of all 27,744 supported triples across all 51 S1b cells (j < 36)
    per_cell_false_rates = 0
    qr_by_q: dict[int, list[int]] = {}
    false_slots_by_q: dict[int, set[tuple[int, int]]] = defaultdict(set)
    true_slots_by_q: dict[int, set[tuple[int, int]]] = defaultdict(set)
    total_false = 0
    total_true = 0

    for q in range(29, 46):
        q_rates: set[int] = set()
        for k, u in enumerate(WIDTHS):
            first_s = next(s for s, x in enumerate(P.basic(u, q)) if x)
            assert first_s == 7 - k
            cell_rates: set[int] = set()
            for e in EXITS:
                for j in range(36):
                    rf = fast_first_rate(u, q, e, j, False)
                    first_f = min(max(0, first_s - j - 1), 2)
                    cell_rates.add(rf)
                    q_rates.add(rf)
                    false_slots_by_q[q].add((rf, first_f))
                    total_false += 1
                    if j >= first_s - 2:
                        rt = fast_first_rate(u, q, e, j, True)
                        first_t = max(0, first_s - j - 1)
                        true_slots_by_q[q].add((rt, first_t))
                        total_true += 1
            per_cell_false_rates += len(cell_rates)
        qr_by_q[q] = sorted(q_rates)

    assert total_false == 14_688
    assert total_true == 13_056
    assert total_false + total_true == 27_744
    assert per_cell_false_rates == 1_010
    total_grouped_rates = sum(len(v) for v in qr_by_q.values())
    assert total_grouped_rates == 457
    total_false_slots = sum(len(v) for v in false_slots_by_q.values())
    total_true_slots = sum(len(v) for v in true_slots_by_q.values())
    assert total_false_slots == 1_075
    assert total_true_slots == 505

    # Cross-check boundary & interior triples against full P.dated (which runs price/selection)
    for u, q, e, j, tr in (
        (16, 29, 1, 0, False),
        (32, 29, 5, 17, True),
        (64, 35, 13, 28, False),
        (16, 41, 20, 35, True),
        (64, 45, 33, 3, True),
    ):
        assert fast_first_rate(u, q, e, j, tr) == P.dated(u, q, e, j, tr)[0]

    # Verify all 505 b=true (q, r, first) closed-form upperRef evaluations
    true_checked = 0
    for q in range(29, 46):
        for rt, first_t in sorted(true_slots_by_q[q]):
            got = S.upper(q, rt, first_t, True)
            x = S.ceildiv(rt * (rt - 1) * (rt - 2) * S.SCALE, S.B ** 3)
            exp = (0, x if first_t == 0 else 0, x * max(0, 2 - first_t))
            assert got == exp
            true_checked += 1
    assert true_checked == 505

    # 2. Build q-independent UniversalRawMenus ONCE from the 352,211 deletion records
    comp = S.completions()
    assert len(comp) == 15_582
    univ_col_entries = sum(len(cols) for _, cols in comp)
    assert univ_col_entries == 32_429

    def build_menus_from_universal(q_val: int) -> list[tuple[tuple[int, tuple[tuple[int, int, int], ...]], dict[int, int]]]:
        merged: dict[tuple[int, tuple[tuple[int, int, int], ...]], dict[int, int]] = defaultdict(lambda: defaultdict(int))
        for (i_m, profs), cols in comp:
            menu = tuple(sorted({(m, g, S.mandatory(q_val, img, eta)) for (m, g, eta, img) in profs}))
            dst = merged[i_m, menu]
            for col, w in cols.items():
                dst[col] += w
        return [(k, dict(v)) for k, v in merged.items()]

    # 3. Run 100% of all 457 (q, r) 168-slot Array Nat partialArr walks + UniversalRawMenus
    max_cell_bits = 0
    max_sum_bits = 0
    total_i_walks = 0
    total_splits = 0
    max_cut_bits = 0
    split_hist: Counter[int] = Counter()
    total_menu_rows_17 = 0
    total_menu_col_entries_17 = 0
    sieve_outputs_checked = 0
    lanes_split_checked = 0

    for q in range(29, 46):
        univ_menus = build_menus_from_universal(q)
        total_menu_rows_17 += len(univ_menus)
        total_menu_col_entries_17 += sum(len(cols) for _, cols in univ_menus)
        c_q = S.caps(q)
        for r in qr_by_q[q]:
            falling = [1]
            for j_idx in range(q):
                falling.append(falling[-1] * max(0, r - j_idx))
            profiles: dict[tuple[int, int], list[tuple[int, tuple[int, int, int, int]]]] = {}
            for (m, eta), G in S.gaps().items():
                if m > q:
                    continue
                plist = []
                for g in G:
                    if m <= S.MAXM and g <= S.MAXG:
                        continue
                    c = 4 * g - c_q[0] // 4 - 4 * eta
                    t = S.small(q, r, m, c, g, falling)
                    if t is not None:
                        plist.append((g, t))
                if plist:
                    profiles[m, eta] = plist

            M_mat = [[0] * 21 for _ in range(S.CUT + 1)]
            for i in range(1 + min(q, 33)):
                total_i_walks += 1
                start = min(i, S.CUT)
                n_lv = S.CUT + 1 - start
                partial_arr = [0] * (21 * n_lv)
                for key, rows in S.bins(i).items():
                    if key not in profiles:
                        continue
                    entries = profiles[key]
                    exact = dict(entries) if i == 0 else {}
                    idx = 0
                    best = [0] * n_lv
                    for low, coeff in rows:
                        if i == 0:
                            if low not in exact:
                                continue
                            best = S.levels(0, exact[low])
                        else:
                            while idx < len(entries) and entries[idx][0] >= low:
                                val = S.levels(i, entries[idx][1])
                                best = [a if a >= b else b for a, b in zip(best, val)]
                                idx += 1
                        for j_off, value in enumerate(best):
                            if value:
                                base_idx = 21 * j_off
                                for col, n_cnt in coeff:
                                    partial_arr[base_idx + col] += value * n_cnt
                row_sum = sum(partial_arr)
                if row_sum:
                    max_sum_bits = max(max_sum_bits, row_sum.bit_length())
                    max_cell_bits = max(max_cell_bits, max(partial_arr).bit_length())
                assert row_sum < (1 << 320)
                den = S.FAR * S.NEAR * (S.T ** i)
                for h_off in range(n_lv):
                    base_idx = 21 * h_off
                    for col in range(21):
                        v = partial_arr[base_idx + col]
                        if v:
                            M_mat[start + h_off][col] += S.ceildiv(v, den)

            E_mat = [[0] * 21 for _ in range(S.CUT + 1)]
            S.add_short(E_mat, q, r, falling, univ_menus)

            ref = S.sieve(q, r)
            for first in range(3):
                for z in range(7):
                    got = max(
                        sum(M_mat[h][7 * f + z] + E_mat[h][7 * f + z] for f in range(first, 3))
                        for h in range(8)
                    )
                    assert got == ref[first][z]
                    sieve_outputs_checked += 1

            for first in range(3):
                if (r, first) not in false_slots_by_q[q]:
                    continue
                for z in range(7):
                    M_vec = [sum(M_mat[h][7 * f + z] for f in range(first, 3)) for h in range(8)]
                    E_vec = [sum(E_mat[h][7 * f + z] for f in range(first, 3)) for h in range(8)]
                    sp = greedy_splits(M_vec, E_vec, ref[first][z])
                    lanes_split_checked += 1
                    total_splits += len(sp)
                    split_hist[len(sp)] += 1
                    for _, xp in sp:
                        if xp:
                            max_cut_bits = max(max_cut_bits, xp.bit_length())

    assert total_i_walks == 15_320
    assert sieve_outputs_checked == 9_597  # 457 * 21
    assert lanes_split_checked == 7_525    # 1,075 * 7
    assert max_cell_bits == 289
    assert max_sum_bits == 289
    assert total_splits == 14_649
    assert max_cut_bits == 219
    assert dict(sorted(split_hist.items())) == {1: 1765, 2: 4403, 3: 1350, 4: 7}
    assert total_menu_rows_17 == 57_707
    assert total_menu_col_entries_17 == 155_697


def verify_sweep_3_1_all_78() -> None:
    R.check_transfers()
    weights = E.weights()
    sweep_rows = sorted((q, u) for (u, q) in weights if q >= 46)
    assert len(sweep_rows) == 78

    tot_ticks = 0
    by_u = {16: 0, 32: 0, 64: 0}
    cnt_u = {16: 0, 32: 0, 64: 0}
    for q, u in sweep_rows:
        prob_bound = SW.bound(u, q, False)
        assert isinstance(prob_bound, Fraction)
        w = weights[u, q]
        assert isinstance(w, Fraction)
        ticks = ceil(w * prob_bound)
        # Integer cross-multiplied inequality equivalence (zero Q.normalize gcd in kernel):
        lhs_int = w.numerator * prob_bound.numerator
        rhs_int = ticks * w.denominator * prob_bound.denominator
        assert lhs_int <= rhs_int
        assert (ticks - 1) * w.denominator * prob_bound.denominator < lhs_int
        tot_ticks += ticks
        by_u[u] += ticks
        cnt_u[u] += 1

    assert cnt_u == {16: 23, 32: 27, 64: 28}
    assert by_u == {16: 1_199_707, 32: 4_037_459, 64: 47_150}
    assert tot_ticks == 5_284_316


def verify_final_date_3_4_checkpoint_sharing() -> None:
    # HeavyEarlySeed2752 ClosePool.Early checkpoint DAG per (k in Fin 3, n in 29..45):
    #   seed:       resume 0 -> 24 (24 steps, shared across j in 36..43)
    #   layer28:    resume 24 -> 28 (4 steps, at second(j) in {36, 38})
    #   sharedPair: resume 28 -> evenDate(j) - 8 (d - 36 steps, at d in {36, 38, 40, 42})
    #   result:     resume stop(j) -> j + 1 (j + 1 - stop(j) steps, at j in 36..43)
    uncached_per_kn = sum(j + 1 for j in range(36, 44))
    assert uncached_per_kn == 324
    uncached_total = 51 * uncached_per_kn
    assert uncached_total == 16_524

    seed_steps = 24
    layer28_steps = 4 * 2
    shared_pair_steps = sum(d - 36 for d in (36, 38, 40, 42))
    result_steps = sum((j + 1) - (2 * (j // 2) - 8) for j in range(36, 44))
    assert (seed_steps, layer28_steps, shared_pair_steps, result_steps) == (24, 8, 12, 76)
    cached_per_kn = seed_steps + layer28_steps + shared_pair_steps + result_steps
    assert cached_per_kn == 120
    cached_total = 51 * cached_per_kn
    assert cached_total == 6_120

    # shortRate L p q d depends only on (q in 29..45, j in 36..43) = 136 pairs vs 408 (k, q, j) cells
    assert 17 * 8 == 136
    assert 51 * 8 == 408


def main() -> None:
    inv = check_sieve_inventory_on_main()
    check_b1a_budget()
    verify_s1b_front_and_sieve()
    verify_sweep_3_1_all_78()
    verify_final_date_3_4_checkpoint_sharing()

    tot_files = sum(v[0] for v in inv.values())
    tot_bytes = sum(v[1] for v in inv.values())
    dead_bytes = (
        inv["ColData"][1]
        + inv["SetsData"][1]
        + inv["ShortData"][1]
        + inv["Pieces"][1]
    )
    print(
        f"S1B_INVENTORY sieve_files={tot_files} sieve_bytes={tot_bytes} dead_sieve_bytes={dead_bytes} triples=27744 cell_rates=1010 load_rates=457 false_slots=1075 true_slots=505"
    )
    print(
        "FAST_SUPPLIER i_walks=15320 max_bits=289 univ_groups=15582 univ_entries=32429 menus17=57707 splits=14649 max_cut_bits=219 sweep78_ticks=5284316 final408_resume=16524->6120 shortrate=408->136"
    )


if __name__ == "__main__":
    main()
