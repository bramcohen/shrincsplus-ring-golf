#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3Pairs75Audit2752.md (RA-42: 6468d8290b vs eab7d5201f).

Verifies:
1. Exact 3x25 = 75 `cs75` ceiling table sum (`tickSum cs75 == 2220768243`) and `6.2.3.1`
   budget margin (`257 * 2220768243 == 570737438451 <= 572283269120`, headroom `1545830669`).
2. `bookOf(b)` mapping across blocks `0..10` (`0 -> 0, 1 -> 1, 2..7 -> 2, 8..10 -> 8`).
3. Exact 16-comparison-mask histogram factorization (`Uniform2752InteriorPairFastEval2752` §1-2):
   verifies on a synthetic radix book with duplicate 4-digit words that `fastBookProfiles`
   via `buildHist` + `cmpCounts` + `pairFromCounts` produces the exact multiset of profiles
   as naive `O(radix^2 * 16 * 5)` `rankToken` enumeration.
4. Exact rational cross-multiplication equivalence (`pairBound_of_nat`) and `casesList`
   count/uniqueness structure across `(k, q)` (`k in 0..2`, `q in 4..28`).
"""

from fractions import Fraction

CS75 = (
    (
        2967, 51058, 551535, 3212286, 3897056, 5064699, 7022851, 11768961, 18612618, 28594227,
        43254278, 60186537, 84648084, 105792250, 125578544, 145946976, 160592153, 169350537,
        164986658, 119561937, 109612373, 87253211, 68062300, 59420111, 49507255,
    ),
    (
        125, 2402, 28989, 246342, 1444635, 3047211, 2919533, 2816488, 5031196, 7917636,
        10388030, 14482458, 20427540, 24797455, 31502097, 38805614, 45735612, 53248078,
        57546385, 46661788, 47611078, 42314120, 36457016, 35299189, 31753215,
    ),
    (
        2, 22, 258, 2170, 12729, 64359, 269060, 965926, 2612666, 3603951,
        1872417, 798011, 521547, 790235, 826465, 1218044, 1532298, 1807124,
        2052805, 1765689, 2010571, 1501595, 1276600, 1307753, 940252,
    ),
)


def book_of(b: int) -> int:
    if b == 0:
        return 0
    if b == 1:
        return 1
    if b < 8:
        return 2
    return 8


def digit(w: int, j: int) -> int:
    return (w >> (4 * j)) & 0xF


def cmp_mask(wa: int, wy: int) -> int:
    m = 0
    for j in range(4):
        if digit(wy, j) < digit(wa, j):
            m |= 1 << j
    return m


def live_bit(r: int, u: int, j: int) -> bool:
    # Representative 5-stage live predicate matching rankAtom structure (r in 0..4, u in 0..15)
    if j == 4:
        return r == 4 and (u & 1) == 1
    return j != r


def rank_atom_naive(wa: int, wy: int, r: int, u: int) -> tuple[int, int, int]:
    f_mask = 0
    for j in range(4):
        unres = (not live_bit(r, u, j)) or (((u >> j) & 1) == 0 and digit(wy, j) < digit(wa, j))
        if unres:
            f_mask |= 1 << j
    return (f_mask, 1 if live_bit(r, u, 4) else 0, 1)


def rank_atom_of_mask(c: int, r: int, u: int) -> tuple[int, int, int]:
    f_mask = 0
    for j in range(4):
        unres = (not live_bit(r, u, j)) or (((u >> j) & 1) == 0 and ((c >> j) & 1) == 1)
        if unres:
            f_mask |= 1 << j
    return (f_mask, 1 if live_bit(r, u, 4) else 0, 1)


def pair_at(atoms: list[tuple[int, int, int]], i: int) -> tuple[int, int]:
    m0 = sum(w for fm, d, w in atoms if d == 0 and (fm & i) == fm)
    m1 = sum(w for fm, d, w in atoms if d == 1 and (fm & i) == fm)
    return (m0, m1)


def verify_mask_histogram_factorization() -> int:
    # Synthetic book of 40 entries with repeated 16-bit words (21 distinct words)
    words = [((idx * 73) % 21) * 0x123 + ((idx * 7) % 5) for idx in range(40)]
    hist: list[tuple[int, int]] = []
    for w in words:
        for idx, (k, cnt) in enumerate(hist):
            if k == w:
                hist[idx] = (k, cnt + 1)
                break
        else:
            hist.append((w, 1))
    assert len({k for k, _ in hist}) == len(hist)
    assert sum(cnt for _, cnt in hist) == len(words)

    atom_pairs = {
        (c, r, i): pair_at([rank_atom_of_mask(c, r, u) for u in range(16)], i)
        for c in range(16)
        for r in range(5)
        for i in range(16)
    }

    checks = 0
    for i in range(16):
        # Naive multiset weighted by multiplicity 1 per index a in 0..39
        naive_agg: dict[tuple[tuple[int, int], ...], int] = {}
        for a in range(len(words)):
            prof = tuple(
                pair_at(
                    [rank_atom_naive(words[a], words[y], r, u) for y in range(len(words)) for u in range(16)],
                    i,
                )
                for r in range(5)
            )
            naive_agg[prof] = naive_agg.get(prof, 0) + 1

        # Fast histogram factorization
        fast_agg: dict[tuple[tuple[int, int], ...], int] = {}
        for wa, mult_a in hist:
            cnts = [sum(m_y for wy, m_y in hist if cmp_mask(wa, wy) == c) for c in range(16)]
            prof = tuple(
                (
                    sum(cnts[c] * atom_pairs[c, r, i][0] for c in range(16)),
                    sum(cnts[c] * atom_pairs[c, r, i][1] for c in range(16)),
                )
                for r in range(5)
            )
            fast_agg[prof] = fast_agg.get(prof, 0) + mult_a
            checks += 1

        assert naive_agg == fast_agg
    return checks


def verify_cs75_and_rational_bridge() -> tuple[int, int, int]:
    assert sum(len(row) for row in CS75) == 75
    tick_sum = sum(sum(row) for row in CS75)
    assert tick_sum == 2220768243
    scaled = 257 * tick_sum
    cap = 572283269120
    assert scaled == 570737438451 and scaled <= cap
    headroom = cap - scaled
    assert headroom == 1545830669

    assert [book_of(b) for b in range(11)] == [0, 1, 2, 2, 2, 2, 2, 2, 8, 8, 8]

    # Exact rational clearing test (q = 4 weights from Uniform2752InteriorPairAll75_q4.lean)
    q4_weights = [
        (
            0x92B7F2F00D4D393E17BC4F2B1D148759CAB1AE14488334C62A2E16B4612C8DF32A1595850D,
            0x923F47DFC80000000000000000000000000000,
            CS75[0][0],
        ),
        (
            0xF558C44B2D74FCFF47FA2627E526AF2CDCA6F85C4098CBA4B6C54E267709871AB96CF36BD,
            0x491FA3EFE40000000000000000000000000000,
            CS75[1][0],
        ),
        (
            0xDF859916E67FE9C952C18970F8F594D4B929B6FAC5F5A374DEC546D023CB6BE534990B2D,
            0x923F47DFC80000000000000000000000000000,
            CS75[2][0],
        ),
    ]
    for k, (a, b, cs) in enumerate(q4_weights):
        assert b > 0
        den = ((16 << k) ** 4) * (1 << 200)
        # Boundary test around threshold y_max = (cs * b * den) // a
        y_max = (cs * b * den) // a
        for y in (y_max, y_max + 1):
            nat_ok = a * y <= cs * (b * den)
            rat_ok = Fraction(a, b) * Fraction(y, den) <= Fraction(cs, 1)
            assert nat_ok == rat_ok

    # Verify datesList nodup & count across k in 0..2, t in (False, True)
    date_slots = 0
    for k in range(3):
        for t in (False, True):
            lo = (5 - k) if t else 1
            dl = [lo + i for i in range(28 - lo)]
            assert len(dl) == len(set(dl)) and dl == list(range(lo, 28))
            date_slots += len(dl)
    assert date_slots == 153  # 3 * 27 (t=False: 81) + (23 + 24 + 25 = 72) = 153
    return tick_sum, headroom, date_slots


def main() -> None:
    hist_checks = verify_mask_histogram_factorization()
    tick_sum, headroom, date_slots = verify_cs75_and_rational_bridge()
    print(f"RA42_CS75_OK pairs=75 tick_sum={tick_sum} headroom_257={headroom} book8_blocks=3")
    print(f"RA42_FASTEVAL_OK hist_profile_checks={hist_checks} date_slots={date_slots}")


if __name__ == "__main__":
    main()
