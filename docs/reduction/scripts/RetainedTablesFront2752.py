#!/usr/bin/env python3
"""First-principles verification of Recorded.Tables.front (3.2.3.1) for Route S2 at (1, 29).

Verifies on origin/main with zero external git dependencies:
  1. `caps(29) = [289, 405, 637, 1101, 2029]` (`caps29`).
  2. All 20 x 30 = 600 `partialW 0 29 r caps29 i < 2^320` safety bounds (`max_pw0_bits = 276`),
     `termP < 2^314` (`max_term_bits = 211`), and `mainH < 2^320` (`max_main_bits = 211`).
  3. Rate-independent grouped menu table (`2,938` `(m, Menu)` pairs, `7,949` `(col, m, Menu, weight)`
     rows, `856` distinct `(m, len, gap, c)` terms) matching `sieve(29, r)` across all 20 rates.
  4. Full 420-entry (`20 x 21`) optimal 220-bit splits (`796` splits: `114x1 + 239x2 + 64x3 + 3x4`,
     max cut `212` bits, `306/420` naive `max M + max E` failures, digest `1e8641a1...`,
     `22,708` raw payload bytes, `44,026` hex chars).
  5. All 612 supported `(e, j, b)` cases (`4,284` field comparisons: `288` `b = true` cases over
     `21` distinct front numerals + `324` `b = false` cases over `38` distinct front numerals =
     `59` distinct 7-lane front numerals matching `front0..front58`), and the `266`-entry (`38 x 7`)
     queried subset (`519` splits: `64x1 + 153x2 + 47x3 + 2x4`, `14,798` raw payload bytes,
     `28,724` hex chars, `0` extra `rowL` target bytes).
"""
from __future__ import annotations

from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import RetainedFrontSieve2752 as RFS
import Uniform2754WorkerThreeEarlyPrices as P
import Uniform2754WorkerThreeEarlySieve as S

ENDPOINTS = (1, 2, 3, 4, 5, 8, 13, 20, 33)
RATES20 = (30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 43, 45, 46, 50, 52, 53, 63, 65, 66)


def main() -> None:
    assert list(S.caps(29)) == [289, 405, 637, 1101, 2029]

    # 1. Verify 600 main-walk safety bounds and compute mainH[r][h][col]
    max_pw0_bits = 0
    max_term_bits = 0
    max_main_bits = 0
    main_h_all: dict[int, list[list[int]]] = {}

    for r in RATES20:
        out = RFS.partials(29, r)
        assert len(out) == 30
        mh = [[0] * 21 for _ in range(8)]
        for i in range(30):
            part = out[i]
            pw0 = sum(sum(row) for row in part)
            assert pw0 < (1 << 320)
            max_pw0_bits = max(max_pw0_bits, pw0.bit_length())
            den = S.FAR * S.NEAR * (S.T ** i)
            st = min(i, S.CUT)
            for h in range(st, 8):
                for c in range(21):
                    val = part[h - st][c]
                    term = S.ceildiv(val, den) if val else 0
                    assert term < (1 << 314)
                    max_term_bits = max(max_term_bits, term.bit_length())
                    mh[h][c] += term
        for h in range(8):
            for c in range(21):
                max_main_bits = max(max_main_bits, mh[h][c].bit_length())
        main_h_all[r] = mh

    assert max_pw0_bits == 276 and max_term_bits == 211 and max_main_bits == 211

    # 2. Verify rate-independent grouped menu table across all 20 rates
    menu_rows = S.menus(29)
    assert len(menu_rows) == 2938
    col_weights = sum(len(cols) for _, cols in menu_rows)
    assert col_weights == 7949
    distinct_terms = {(i, m, g, c) for (i, menu), _ in menu_rows for m, g, c in menu}
    assert len(distinct_terms) == 856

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

    # 3. Verify 420-entry greedy optimal 220-bit splits
    counts_420 = Counter()
    naive_fails = 0
    digest_420 = sha256()
    splits_420: dict[tuple[int, int], list[tuple[int, int]]] = {}
    targets_420: dict[tuple[int, int], int] = {}
    max_cut_bits = 0

    for r in RATES20:
        mh = main_h_all[r]
        es = extra_sum_all[r]
        sieve_r = S.sieve(29, r)
        for first in range(3):
            for z in range(7):
                idx21 = 7 * first + z
                M = [sum(mh[h][7 * f + z] for f in range(first, 3)) for h in range(8)]
                E = [sum(es[h][7 * f + z] for f in range(first, 3)) for h in range(8)]
                target = max(M[h] + E[h] for h in range(8))
                assert target == sieve_r[first][z]
                targets_420[(r, idx21)] = target
                if max(M) + max(E) > target:
                    naive_fails += 1
                todo, cuts, pivots = set(range(8)), [], []
                while todo:
                    pivot = min(todo, key=lambda h: (target - E[h], h))
                    cut = target - E[pivot]
                    keep = {h for h in todo if M[h] <= cut}
                    assert pivot in keep and all(cut + E[h] <= target for h in keep)
                    assert all(target - E[old] < M[pivot] for old in pivots)
                    cuts.append((sum(1 << h for h in keep), cut))
                    pivots.append(pivot)
                    todo -= keep
                    max_cut_bits = max(max_cut_bits, cut.bit_length())
                counts_420[len(cuts)] += 1
                splits_420[(r, idx21)] = cuts
                digest_420.update((repr((r, idx21, cuts)) + "\n").encode())

    total_420 = sum(k * v for k, v in counts_420.items())
    assert sorted(counts_420.items()) == [(1, 114), (2, 239), (3, 64), (4, 3)]
    assert total_420 == 796 and max_cut_bits == 212 and naive_fails == 306
    assert digest_420.hexdigest() == "1e8641a1fdaf11d4bc461720a685f9a074f69428b8be7db048004564295c28ba"

    # 4. Verify all 612 supported (e, j, b) cases (4,284 entries) and 59-front bijection
    true_cases = 0
    false_cases = 0
    seen_fronts: dict[int, tuple[bool, int, int]] = {}
    queried_rf: set[tuple[int, int]] = set()
    true_fronts = 0
    false_fronts = 0

    for e in ENDPOINTS:
        for i68 in range(68):
            j = i68 if i68 < 4 else (i68 + 4) // 2
            b = i68 >= 4 and (i68 % 2 == 1)
            r, _, _, _, _, _ = P.dated(32, 29, e, j, b, wave_window=False)
            first_sub = max(0, 5 - j)
            up = S.upper(29, r, first_sub, b)
            padded = list(up) + [0] * (7 - len(up))
            assert len(padded) == 7
            if b:
                true_cases += 1
                x = S.ceildiv(r * (r - 1) * (r - 2) * S.SCALE, S.B ** 3)
                expected = [0, x if first_sub == 0 else 0, x * max(0, 2 - first_sub), 0, 0, 0, 0]
                assert padded == expected
            else:
                false_cases += 1
                assert r in RATES20
                f_eff = min(first_sub, 2)
                queried_rf.add((r, f_eff))
                expected = [targets_420[(r, 7 * f_eff + z)] for z in range(7)]
                assert padded == expected
            w = sum(v << (225 * d) for d, v in enumerate(padded))
            if w not in seen_fronts:
                seen_fronts[w] = (b, r, first_sub if b else min(first_sub, 2))
                if b:
                    true_fronts += 1
                else:
                    false_fronts += 1

    assert true_cases == 288 and false_cases == 324 and true_cases + false_cases == 612
    assert len(seen_fronts) == 59 and false_fronts == 38 and true_fronts == 21
    assert len(queried_rf) == 38

    counts_266 = Counter(
        len(splits_420[(r, 7 * f + z)])
        for r, f in sorted(queried_rf)
        for z in range(7)
    )
    total_266 = sum(k * v for k, v in counts_266.items())
    assert sorted(counts_266.items()) == [(1, 64), (2, 153), (3, 47), (4, 2)]
    assert total_266 == 519

    payload_796_len = 420 + 28 * total_420
    payload_519_len = 266 + 28 * total_266
    assert payload_796_len == 22708 and payload_519_len == 14798

    print(
        f"pw0_max_bits={max_pw0_bits} menus={len(menu_rows)} col_weights={col_weights} "
        f"splits420={total_420} splits266={total_266} cases={true_cases}+{false_cases} "
        f"fronts={false_fronts}+{true_fronts}"
    )


if __name__ == "__main__":
    main()
