"""Verify every sub-object and 75-pair figure that moves vs stays invariant between
buggy bookOf (b >= 8 -> 3: 1445, middle) and corrected bookOf (b >= 8 -> 8: 2025, last).
"""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import ceil, gcd
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))

import Uniform2752InteriorBandTicks as ticks_mod
import Uniform2754WorkerThreeEarlyWords as CH
import Uniform2754WorkerThreeInteriorFold as F

STRICT_TAB = [
    [0, 0, 37114784, 3750766465288, 7654658310587736],
    [2320, 127136708, 818112301176, 1106886320492880, 0],
    [78740632, 329921788500, 419139834986616, 169829918060528976, 0],
    [215389451032, 327825869830604, 201188506845130680, 30378770757372290160, 0],
    [341024534783368, 290211397139963748, 96643167422847953208, 5913427265849148139536, 0],
    [450011273489368600, 248253913629430451468, 46997849988107012025336, 1217417430688929298544880, 0],
    [544196622107750743912, 210025606408234890113220, 23153839181010673667959416, 261068162402325801748232976, 0],
    [626191398489479041131832, 177537170958688435165283564, 11535600779716380850603103160, 57771006595135976420560976880, 0],
    [698400424565142426396796168, 150758287954658506571455916388, 5800193327000639221660892682168, 13109234977548439422975376259856, 0],
    [762856744689881210030573849560, 128970844728188861211904559690828, 2938087492577513596772526685314936, 3036767431662066199706072731300080, 0],
    [821215111569026505869654083431592, 111304594440208349508320199665409540, 1497276842446202908595577612155412216, 715751103701396304681866293583548176, 0],
    [874793755796611865336585634836000632, 96947252774116051725747664723238359724, 766815270154707106667240762645925962040, 171201610111121953574897633191261820400, 0],
    [924630745386935405721846368513597898568, 85212722499271237623171995298208563038628, 394346358025231770801956945170637235484728, 41472375251529122726752115614687581704976, 0],
]

GUARD_MULTS = [
    (1020 ** 4) * 24 * (2048 ** 4),
    (1020 ** 3) * 24 * (2048 ** 3),
    (1020 ** 2) * 12 * (2048 ** 2),
    1020 * 4 * 2048,
    1,
]


@cache
def fast_terminal_vec(rate: int) -> tuple[tuple[int, int], ...]:
    g = max(1, rate)
    digits = []
    for h in range(5):
        best = 0
        cs = [h] if h < 4 else list(range(4, 13))
        for c in cs:
            row = STRICT_TAB[c]
            num = sum(row[i] * (g ** i) * GUARD_MULTS[i] for i in range(5)) << 200
            den = (1020 ** (c + 5)) * 24 * (2048 ** 4) * (16 ** max(0, c - 4))
            val = (num + den - 1) // den
            if val > best:
                best = val
        digits.append((best, 0))
    return tuple(digits)


def eval_lean_band_both(u: int, q: int, j: int, triple: bool, e: int, previous: int, prices) -> tuple[int, int]:
    """Simultaneously propagate bookOf=8 and bookOf=3 in one pass, sharing all block 0..7 matrices."""
    k_idx = (16, 32, 64).index(u)
    first = max(0, 6 - k_idx - j)
    last = 2 if triple else 6
    g0 = prices.guard[0] if len(prices.guard) > 0 else 1
    g1 = prices.guard[1] if len(prices.guard) > 1 else 1
    V8 = {0: fast_terminal_vec(g0), 4: fast_terminal_vec(g1)}
    V3 = {0: V8[0], 4: V8[4]}
    Z8 = {}
    Z3 = {}
    for b in reversed(range(11)):
        i = 4 * b
        hi = F.J.cap(u, b, e)
        lo = F.J.cap(u, b, previous) if previous else 0
        flags = range(1 << min(3, b)) if b <= 9 else (0, 2, 4, 6)
        rel = min(4, max(-1, j - i))
        local = tuple((l, i + l - j) for l in range(4) if j < i + l <= j + last)
        Y8, Y3 = {}, {}
        next_Z8, next_Z3 = {}, {}
        for f in flags:
            sites = prices.arrivals[f >> 1][i : i + 4]
            charges = tuple(x[f] for x in prices.slots[i : i + 4])
            if b < 8:
                book = 0 if b == 0 else (1 if b == 1 else 2)
                plain8 = plain3 = F.matrix(book, sites, hi, lo, charges, rel, False)
                free_ops8 = free_ops3 = {
                    d: F.matrix(book, sites, hi, lo, charges, rel, False, free=1 << l)
                    for l, d in local
                }
                force_ops8 = force_ops3 = {
                    d + 6: F.matrix(book, sites, hi, lo, charges, rel, False, force=l)
                    for l, d in local if sites[l]
                }
            else:
                is_last = b >= 9
                plain8 = F.matrix(3, sites, hi, lo, charges, rel, is_last)
                plain3 = F.matrix(2, sites, hi, lo, charges, rel, is_last)
                free_ops8 = {
                    d: F.matrix(3, sites, hi, lo, charges, rel, is_last, free=1 << l)
                    for l, d in local
                }
                free_ops3 = {
                    d: F.matrix(2, sites, hi, lo, charges, rel, is_last, free=1 << l)
                    for l, d in local
                }
                force_ops8 = {
                    d + 6: F.matrix(3, sites, hi, lo, charges, rel, is_last, force=l)
                    for l, d in local if sites[l]
                }
                force_ops3 = {
                    d + 6: F.matrix(2, sites, hi, lo, charges, rel, is_last, force=l)
                    for l, d in local if sites[l]
                }

            terms = None
            if b == j // 4:
                before_b = 28 if b == 0 else (18 if b == 1 else 12)
                centers_b = 29 if b == 0 else (7 if b == 1 else 4)
                terms = F.first_terms(
                    q, first, triple, prices.front[f], hi, centers_b, before_b, F.J.mix
                )

            for V_cur, Z_cur, Y_cur, next_Z, pl_op, fr_ops, fo_ops in (
                (V8, Z8, Y8, next_Z8, plain8, free_ops8, force_ops8),
                (V3, Z3, Y3, next_Z3, plain3, free_ops3, force_ops3),
            ):
                a = F.advance(pl_op, V_cur, f)
                extra = {d: F.advance(pl_op, v, f) for d, v in Z_cur.items()}
                for d, op in fr_ops.items():
                    extra[d] = F.advance(op, V_cur, f)
                for d6, op in fo_ops.items():
                    extra[d6] = F.advance(op, V_cur, f)
                if terms is not None:
                    extra[0] = a
                    row = []
                    for c_idx, mix in enumerate(terms):
                        total = over = 0
                        for d, v in extra.items():
                            full, new = v[c_idx]
                            w_d = mix[d] if d < len(mix) else 0
                            total += full * w_d
                            over += new * w_d
                        row.append((total, over))
                    Y_cur[f] = F.rounded(row, F.DEN * F.W.FRONT)
                else:
                    Y_cur[f] = F.rounded(a)
                    for d, v in extra.items():
                        next_Z.setdefault(d, {})[f] = F.rounded(v)
        V8, Z8 = Y8, next_Z8
        V3, Z3 = Y3, next_Z3
    assert not Z8 and not Z3
    initial = F.W.initial(u, q)[:29]
    val8 = sum(a * b for a, (_, b) in zip(initial, V8[0], strict=True))
    val3 = sum(a * b for a, (_, b) in zip(initial, V3[0], strict=True))
    return val8, val3


def eval_load_desc(q: int):
    assert F.J.S.sieve is ticks_mod.grid.original
    plan = ticks_mod.load(ROOT / "src/Uniform2752InteriorBandPlan.lean")
    out = []
    for (u, q_p, j, branch), digit in plan:
        if q_p != q:
            continue
        k = (16, 32, 64).index(u)
        triple = bool(branch)
        prev = 0
        for e in ticks_mod.frozen.caps(q, digit):
            prices = F.P.rates(u, q, e, j, triple, cover_price=F.price)
            y8, y3 = eval_lean_band_both(u, q, j, triple, e, prev, prices)
            out.append((k, q, int(triple), e, j, prev, y8, y3))
            prev = e
    return out


def check_local_subobjects():
    w2, w3 = CH.words(2), CH.words(3)
    assert (len(w2), sum(w2.values())) == (375, 1445)
    assert (len(w3), sum(w3.values())) == (315, 2025)
    p2, p3 = CH.profiles(2), CH.profiles(3)
    assert sum(1 for s in range(16) if p2[s] != p3[s]) == 16
    assert (sum(len(g) for g in p2), sum(len(g) for g in p3)) == (1838, 1559)

    valid_pairs = [(sup, -1) for sup in range(16)] + [
        (sup, d) for sup in range(16) for d in range(4) if (sup >> d) & 1
    ]
    assert len(valid_pairs) == 48
    tables_moved = cells_moved = cells_total = 0
    for sup, force in valid_pairs:
        m2, m3 = F.masks(2, sup, force), F.masks(3, sup, force)
        if m2 != m3:
            tables_moved += 1
        for cell in m2:
            cells_total += 1
            if m2[cell] != m3[cell]:
                cells_moved += 1
        for hi, lo in [(1, 0), (4, 2), (12, 6), (28, 12), (33, 0)]:
            assert F.tail(2, sup, force, hi, lo) == F.tail(3, sup, force, hi, lo)
    assert (tables_moved, cells_moved, cells_total) == (48, 4542, 4880)

    vals2 = list(F.W.coefficients(2, 15, -1))
    vals3 = list(F.W.coefficients(3, 15, -1))
    b8_moved = b9_moved = 0
    for m_arr in range(1, 6):
        for c_in in range(5):
            for c_out in range(c_in + m_arr + 1):
                fs2 = F.W.pack([vals2[s][m_arr][c_in][c_out] for s in range(16)])
                fs3 = F.W.pack([vals3[s][m_arr][c_in][c_out] for s in range(16)])
                den2 = 1445 * ((16 * 1445) ** (c_in + m_arr))
                den3 = 2025 * ((16 * 2025) ** (c_in + m_arr))
                if Fraction(fs2[0], den2) != Fraction(fs3[0], den3):
                    b8_moved += 1
                if Fraction(sum(fs2), den2) != Fraction(sum(fs3), den3):
                    b9_moved += 1
    assert (b8_moved, b9_moved) == (130, 0)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_local_subobjects()

    weights_lean = {}
    for q in range(4, 29):
        txt = (ROOT / f"src/Uniform2752InteriorBandTicks_q{q}.lean").read_text(encoding="utf-8")
        for m in re.finditer(
            r"theorem weight_(\d)_(\d+) : W \d \d+ = \((0x[0-9a-f]+) : ℚ\) / (0x[0-9a-f]+)",
            txt,
        ):
            k_i, q_i = int(m[1]), int(m[2])
            a_val, b_val = int(m[3], 16), int(m[4], 16)
            assert gcd(a_val, b_val) == 1 and b_val > 0
            weights_lean[k_i, q_i] = (a_val, b_val)
    assert len(weights_lean) == 75

    workers = min(18, os.cpu_count() or 4)
    all_cases = []
    # Descending q = 28..4 starts heaviest loads at t=0 and keeps each load's tariff/sieve cache hot
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for recs in pool.map(eval_load_desc, range(28, 3, -1)):
            all_cases.extend(recs)
    all_cases.sort(key=lambda r: (r[0], r[1], r[2], r[3], r[4]))
    assert len(all_cases) == 9704

    moved_cases = sum(1 for r in all_cases if r[6] != r[7])
    zero_cases = sum(1 for r in all_cases if r[6] == 0 and r[7] == 0)
    assert moved_cases == 9695 and zero_cases == 9

    pair_y8 = {(k, q): 0 for k in range(3) for q in range(4, 29)}
    pair_y3 = {(k, q): 0 for k in range(3) for q in range(4, 29)}
    for k, q, _, _, _, _, y8, y3 in all_cases:
        pair_y8[k, q] += y8
        pair_y3[k, q] += y3

    moved_pairs = sum(1 for k in range(3) for q in range(4, 29) if pair_y8[k, q] != pair_y3[k, q])
    assert moved_pairs == 75

    sum_ceil8 = sum_ceil3 = 0
    for k in range(3):
        u = 16 << k
        for q in range(4, 29):
            a, b = weights_lean[k, q]
            den_shift = (u ** q) * (1 << 200)
            sum_ceil8 += ceil(Fraction(a * pair_y8[k, q], b * den_shift))
            sum_ceil3 += ceil(Fraction(a * pair_y3[k, q], b * den_shift))

    cases_sha = sha256(
        "".join(f"{k} {q} {t} {e} {j} {p} {y8} {y3}\n" for (k, q, t, e, j, p, y8, y3) in all_cases).encode("ascii")
    ).hexdigest()
    assert cases_sha == "4b256c5af133bd0b61c96dee5ae4ffc5205f4a963a0173f8ae991e57f3260183"
    assert sum_ceil8 == 2209045034 and sum_ceil3 == 1970512257
    print(
        "BOOKOF_LOCAL: profiles_moved=16/16 masks_moved=48/48 mask_cells_moved=4542/4880 tail_moved=0/240 rawTail_b8_moved=130/150 rawTail_b9_10_moved=0/150"
    )
    print(
        f"BOOKOF_GLOBAL: moved_cases={moved_cases}/9704 moved_pairs={moved_pairs}/75 sum_ceil_book8={sum_ceil8} sum_ceil_book3={sum_ceil3} delta_ticks={sum_ceil8 - sum_ceil3} sha256={cases_sha}"
    )


if __name__ == "__main__":
    main()
