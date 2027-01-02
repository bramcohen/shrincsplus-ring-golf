"""Verify RP-1 stopped-chain residual leak structure, LowBalance ledger, and exact rational blowup of <11-stage coarser bounds."""
from fractions import Fraction
from functools import cache, lru_cache
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SRC = ROOT / "src"
sys.path.insert(0, str(HERE))

from Uniform2754WorkerThreeSixFlow import incoming, young
from Uniform2754WorkerThreeSixInputs import WIDTHS, G, deck, scale, weight
from Uniform2754WorkerThreeSixPrefix import D, streams
from Uniform2754WorkerThreeSixRank import group, kind
from Uniform2754WorkerThreeWalkSum import read_prices


@cache
def terms(a, k, e, l, i, j):
    out = []
    for h in range(2):
        for t, values in enumerate(group(a, k, e, l, i, h)):
            if t < 2 and not j and not h:
                continue
            for s, n in enumerate(values):
                if n:
                    out.append((h, s, 0 if s == k + e + l else t, n))
    return out


def eval_q3_post7_cap1():
    """Exact rational dutyPrice at q=3 when post-date-7 oneBook is coarsened to <= 1."""
    q = 3
    minimum = 2
    bits = 16 * q
    mask = (1 << bits) - 1

    def entrants(u, b, k, x, y, z, ty, tz):
        n = q - k - x
        packed = incoming(u, b, n, y, z, ty, tz, q, bits)
        rows = []
        for l in range(n + 1):
            for e in range(n - l + 1):
                g = (packed >> (bits * (e + (q + 1) * l))) & mask
                if g:
                    rows.append((e, l, g))
        return rows

    def end(off, k, x, y, z, tx, ty, tz):
        val = 0
        for e, l, g in entrants(16, 7, k, x, y, z, ty, tz):
            c = k + e + l
            if c <= q - minimum:
                # Probability 1 summed across all 4 labels d in Fin 4
                price = 4 * 8 * (23120 ** (c + 1)) * G
                val += g * (4096 ** (q - e - l)) * (23120 ** (q - c)) * price
        return val

    @lru_cache(maxsize=None)
    def walk(u, b, i, k, x, y, z, tx, ty, tz):
        if b == 7:
            return end(i, k, x, y, z, tx, ty, tz)
        den, _ = scale(u, b)
        radix = 255 if b < 2 else 1445
        tot = 0
        for e, l, g in entrants(u, b, k, x, y, z, ty, tz):
            c = k + e + l
            rem = min(y, q - x - c)
            coeff = (den ** (q - e - l)) * ((16 * radix) ** (q - c))
            tot += g * coeff * sum(
                v * walk(u if b < 4 else 16, b + 1, h, s, c - s, x, rem, t, tx, ty if rem else 0)
                for h, s, t, v in terms(kind(u, b), k, e, l, i, True)
            )
        return tot

    def stage(u, b, w):
        total = 0
        den, _ = scale(u, b)
        radix = 255 if b < 2 else 1445
        for k, x, y, tx, ty, z, width in young(u, b, w, q):
            for l in range(q - k - x + 1):
                for e in range(q - k - x - l + 1):
                    g = (z >> (width * (e + (q + 1) * l))) & ((1 << width) - 1)
                    if g:
                        c = k + e + l
                        rem = min(y, q - x - c)
                        coeff = (den ** (q - e - l)) * ((16 * radix) ** (q - c))
                        total += g * coeff * sum(
                            v * walk(u if b < 4 else 16, b + 1, h, s, c - s, x, rem, t, tx, ty if rem else 0)
                            for h, s, t, v in terms(kind(u, b), k, e, l, 0, 0)
                        )
        return Fraction(total, D * deck(u, b, q))

    tot = Fraction(0)
    for u in WIDTHS:
        w = list(streams(u, q))
        z = sum(v * end(2, *st) for st, v in w[6].items())
        vals = [Fraction(z, D * deck(u, 7, q))] + [stage(u, b, w[b - 1]) for b in range(6, 0, -1)]
        for val in vals:
            tot += weight(u, q) * val
    return tot


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")

    # 1. Verify exact three-import / dead-wrapper structure in src/
    lf_nat = (SRC / "Uniform2752LocalFourNatural.lean").read_text()
    cwf = (SRC / "Uniform2752ChainWarmFour.lean").read_text()
    assert "import Uniform2752ChainWarmFour" in lf_nat
    assert "import Uniform2754ChainWarmProofQ3" in cwf
    for dead_thm in ("posted_le_adjusted ", "four_at_natural ", "four_total_at ", "direct_le_grouped", "four_total_of_delta_at"):
        assert dead_thm not in lf_nat, f"Unexpected use of {dead_thm}"

    post_lag = (SRC / "Uniform2754ChainRimPostLagLoad.lean").read_text()
    assert "import Uniform2754OutsideTripleOwnerKeepTotal" in post_lag
    assert "import Uniform2754ChainRimLedger" in post_lag
    for unused in ("LossDeck", "lossRoll", "lossRate", "firstLoss", "breach", "Due"):
        assert unused not in post_lag, f"Unexpected {unused} in ChainRimPostLagLoad"

    m1_src = (SRC / "Uniform2752M1.lean").read_text()
    lb_src = (SRC / "LowBalance2752.lean").read_text()
    assert "import Uniform2752Receipt" in m1_src
    assert "Receipt" not in lb_src and "numerical26" not in lb_src

    # 2. Verify LowBalance exact rational headroom and pairTicks + terminal arithmetic
    ret_asm = (SRC / "Uniform2752RetainAssembly.lean").read_text()
    m = re.search(r"def pairTicks : List ℕ :=\s*\[([0-9,\s]+)\]", ret_asm)
    assert m
    pair_ticks = [int(x.strip()) for x in m.group(1).split(",") if x.strip()]
    assert len(pair_ticks) == 28
    assert sum(pair_ticks) == 1_016_573_717

    F_cap = Fraction(1136, 1)
    T_cap = Fraction(117_578_906, 10**6)
    D_cap = Fraction(1_016_573_717, 10**6)
    assert D_cap + T_cap == Fraction(1_134_152_623, 10**6)
    assert F_cap - (D_cap + T_cap) == Fraction(1_847_377, 10**6)

    J_live = Fraction(2_530_580_843, 1 << 20)
    J_tight = Fraction(4271, 2)
    L_cap = Fraction(1144, 1)
    balance_cap = Fraction(47115, 10)

    live_room = balance_cap - (F_cap + J_live + L_cap)
    tight_room = balance_cap - (F_cap + J_tight + L_cap)
    assert float(round(live_room, 6)) == 18.150044
    assert tight_room == Fraction(296, 1)

    max_extra_above_exact_F_tight = balance_cap - ((D_cap + T_cap) + J_tight + L_cap)
    assert max_extra_above_exact_F_tight == Fraction(297_847_377, 10**6)

    # 3. Verify Walk terminal prices and load weights w(u, q) across q = 3..28
    prices_exact, _ = read_prices()
    assert sum(sum(r) for r in prices_exact.values()) == 103_713_903_664
    assert sum(prices_exact[3]) < 500
    low_3_10 = sum(sum(prices_exact[q]) for q in range(3, 11))
    mid_11_15 = sum(sum(prices_exact[q]) for q in range(11, 16))
    hi_16_28 = sum(sum(prices_exact[q]) for q in range(16, 29))
    assert low_3_10 + mid_11_15 + hi_16_28 == 103_713_903_664

    all_weights = [weight(u, q) for q in range(3, 29) for u in WIDTHS]
    min_w = min(all_weights)
    max_w = max(all_weights)
    sum_w = sum(all_weights)
    assert min_w == weight(64, 28) and min_w > 10**32
    assert max_w == weight(16, 9) and max_w > 10**36
    assert sum_w > 10**37

    # 4. Verify exact rational blowup of coarsening post-date-7 oneBook to <= 1 at q = 3 alone
    q3_coarse_uG = eval_q3_post7_cap1()
    q3_int = int(q3_coarse_uG)
    assert q3_int == 23_573_347_032_402_381
    assert q3_coarse_uG > max_extra_above_exact_F_tight * (79 * 10**12)

    print(f"rp1_leaks_verified 3 pair_sum {sum(pair_ticks)} walk_nG 103713903664 min_weight_gt_1e32 {min_w > 10**32}")
    print(f"low_room_live_uG {float(live_room):.6f} tight_uG {int(tight_room)} q3_post7_cap1_int {q3_int}")


if __name__ == "__main__":
    main()
