"""Falsifier and exhaustive checker for the repaired M13 tailExact & core-packing handoff.

Verifies:
1. coreK.mass == 2^416 * 14! (v_2 = 427), falsifying the 533-valuation universal divisor;
2. Exhaustive tailExact coreK T == True and d = 4*e + 17*m <= 410 <= 416 across all
   block shapes (33,29), (18,7), (12,4), supports 0..15, forces 0..4, c, and m (max e = 43, max d = 410);
3. Explicit 2^421 falsifier at sites = [65536, 65536, 0, 0], force = 0, c = h = 0 (t.2.2 > 2^421)
   across all four representative books {0, 1, 2, 8};
4. Analytical 431-bit bound 7*D*L + 320*D*2048^4 < 8*D*L < 2^424 < 2^431, plus exhaustive check
   at worst-case capped sites (65536 on supported days) across all books {0, 1, 2, 8},
   supports 0..15, forces 0..4, and (c, h) cells that Core.masks != none and Core.core != none.
"""

from math import factorial
from pathlib import Path
import sys

SCRIPTS = Path(__file__).resolve().parent
if not (SCRIPTS / "Uniform2754WorkerThreeInteriorFold.py").exists():
    SCRIPTS = Path("/Users/bram/ring-fts-project/gemini-g1/pub-carbon-2/docs/reduction/scripts")
sys.path.insert(0, str(SCRIPTS))

import Uniform2754WorkerThreeInteriorFold as F

CORE_K_DEN = 1742594033425311077588470333440
CORE_K_ORDER = 360360
CORE_K_U = 32
CORE_K_B = 2048
CORE_K_FIELD = 431
CORE_K_SMALL = 5
CORE_K_RATIO = 16
CORE_K_MASS = (
    14753210815153767444434454405483164890390390139623369557372971101225300985693582981174335816399764261768769100922477572364894148440883200
)
LAW_MASS = 1 << 320


def v2(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


def check_tail_exact():
    assert CORE_K_MASS == (1 << 416) * factorial(14)
    assert v2(CORE_K_MASS) == 427
    old_univ = (16 ** 43) * (16 ** 28) * ((2 * 2048 * 32) ** 14) * factorial(14)
    assert v2(old_univ) == 533
    assert CORE_K_MASS % old_univ != 0

    shapes = [(33, 29), (18, 7), (12, 4)]
    max_e = 0
    max_d = 0
    checked = 0
    for before, k_lim in shapes:
        for support in range(16):
            for force in range(5):
                forced = 1 if force != 0 else 0
                ms = (15 - forced) if support != 0 else 1
                for c in range(min(before + 1, 29)):
                    for m in range(ms):
                        e = c + m + forced + max(c - k_lim, 0)
                        d = 4 * e + 17 * m
                        assert m + forced <= 14
                        assert d <= 410 <= 416
                        div = (
                            (16 ** (c + m + forced))
                            * (CORE_K_RATIO ** max(c - k_lim, 0))
                            * ((2 * CORE_K_B * CORE_K_U) ** m)
                            * factorial(m)
                        )
                        assert div == (1 << d) * factorial(m)
                        assert CORE_K_MASS % div == 0
                        if e > max_e:
                            max_e = e
                        if d > max_d:
                            max_d = d
                        checked += 1
    assert max_e == 43
    assert max_d == 410
    return checked, max_e, max_d


def lean_weights(sites: list[int], c: int, force: int) -> list[list[tuple[int, int, int]]]:
    p = max(sites) if sites else 0
    if force != 0:
        acc_list = []
        acc_prod = 1
        for m in range(14):
            acc_list.append([(force, m, acc_prod * (CORE_K_DEN // (CORE_K_U ** m)))])
            acc_prod = acc_prod * max(0, p - (c + m) * CORE_K_U)
        return acc_list
    else:
        acc_list = [[(0, 0, CORE_K_DEN)]]
        acc_prod = 1
        for i in range(14):
            m = i + 1
            scale = acc_prod * (CORE_K_ORDER // m) * (CORE_K_U ** (14 - m))
            row = [
                (idx + 1, m - 1, (s_val - c * CORE_K_U) * scale)
                for idx, s_val in enumerate(sites)
                if c * CORE_K_U < s_val
            ]
            acc_list.append(row)
            acc_prod = acc_prod * max(0, p - (c + m) * CORE_K_U)
        return acc_list


def check_core_packing():
    assert CORE_K_DEN == 4096 * CORE_K_ORDER * (CORE_K_U ** 14)
    D = CORE_K_DEN
    L = LAW_MASS
    err_cap = 5 * 4 * 16 * D * (2048 ** 4)
    assert err_cap < D * L
    analytic_upper = 7 * D * L + err_cap
    assert analytic_upper < 8 * D * L < (1 << 424) < (1 << CORE_K_FIELD)

    # 1. Verify g6r7's explicit 2^421 counterexample across all 4 representative books:
    # Lean bookOf in {0, 1, 2, 8} corresponds to Python book enum in {0, 1, 2, 3}.
    falsifier_sites = [65536, 65536, 0, 0]
    min_counterexample_bits = 999
    for py_book in range(4):
        tab0 = F.masks(py_book, 0b0011, -1)
        tab1 = F.masks(py_book, 0b0011, 0)
        tab2 = F.masks(py_book, 0b0011, 1)
        tabs = {0: tab0, 1: tab1, 2: tab2}
        rows = lean_weights(falsifier_sites, 0, 0)[:5]
        # At c = 0, h = 0, hi = 33, lo = 0: m = 0 and m = 1..4 all satisfy 0 <= m <= hi
        bound = 0
        for m in range(5):
            for d_enc, j_law, w_mult in rows[m]:
                _, vw2 = tabs[d_enc][0, 0, j_law]
                bound += w_mult * vw2
        assert bound * 16 >= 29 * D * L
        assert bound > (1 << 421)
        assert bound < 8 * D * L < (1 << 424) < (1 << 431)
        min_counterexample_bits = min(min_counterexample_bits, bound.bit_length())

    # 2. Exhaustively check worst-case capped sites (65536 on every supported bit)
    # across all 4 books, all supports 0..15, all valid forces, and all (c, h) cells.
    max_cell_bound = 0
    cell_checks = 0
    mask_checks = 0
    for py_book in range(4):
        k_lim, _ = F.limits(py_book)
        _, _, after = F.W.sizes(py_book)
        for support in range(16):
            sites = [65536 if (support >> i) & 1 else 0 for i in range(4)]
            # Check masks succeeds for d_enc = 0 and every supported d_enc in 1..4
            tabs = {0: F.masks(py_book, support, -1)}
            mask_checks += 1
            for i in range(4):
                if (support >> i) & 1:
                    tabs[i + 1] = F.masks(py_book, support, i)
                    mask_checks += 1
            forces = [0] + [i + 1 for i in range(4) if (support >> i) & 1]
            for force in forces:
                forced = 1 if force != 0 else 0
                active = CORE_K_SMALL if support != 0 else 1
                for c in range(k_lim):
                    rows = lean_weights(sites, c, force)[:active]
                    for h in range(min(c + forced + active, after + 1)):
                        bound = 0
                        for m in range(active):
                            if h <= m + c + forced <= h + 35:
                                for d_enc, j_law, w_mult in rows[m]:
                                    _, vw2 = tabs[d_enc][c, h, j_law]
                                    bound += w_mult * vw2
                        assert bound < 8 * D * L < (1 << 424) < (1 << CORE_K_FIELD)
                        if bound > max_cell_bound:
                            max_cell_bound = bound
                        cell_checks += 1
    return mask_checks, cell_checks, min_counterexample_bits, max_cell_bound


def main():
    tail_checked, max_e, max_d = check_tail_exact()
    mask_checks, cell_checks, ce_bits, max_bound = check_core_packing()
    print(
        f"M13_TAIL_EXACT: checked={tail_checked} max_e={max_e} max_d={max_d} mass_v2=427 old_div_v2=533"
    )
    print(
        f"M13_CORE_PACKING: masks={mask_checks} cells={cell_checks} counterexample_min_bits={ce_bits} max_bound_bits={max_bound.bit_length()} guard_bits=431"
    )


if __name__ == "__main__":
    main()
