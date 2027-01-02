#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3L3AsmAudit2752.md (RA-46: 5667f2d751 RL-23 / L.3.ASM).

Verifies:
1. Exact `coreK.mass == 2^416 * 14!` and `tailDivides` divisibility guard (`buildTailIn_tailExact`)
   across all canonical block indices `b in 0..10`, `c in 0..before(b)`, `m + f <= 14`:
   - `b = 0`: `(before, k) = (28, 29)` (`28 <= k`)
   - `b = 1`: `(before, k) = (18, 7)` (`before <= 18 and 7 <= k`)
   - `b >= 2`: `(before, k) = (12, 4)` (`before <= 12 and 4 <= k`)
2. Budget scaling consistency between `integrated` (`totalCost <= 4271/2`, i.e., `2^20 * 4271/2 = 2239234048`)
   and `L.3.ASM` target `2530580843` (`+291346795` slack), plus `cs75` price ceiling `257 * 2220768243 <= 572283269120`.
"""

from fractions import Fraction
from math import factorial

CORE_K_MASS = (
    14753210815153767444434454405483164890390390139623369557372971101225300985693582981174335816399764261768769100922477572364894148440883200
)


def book_before_k(b: int) -> tuple[int, int]:
    if b == 0:
        return (28, 29)
    if b == 1:
        return (18, 7)
    return (12, 4)


def verify_tail_exact() -> int:
    assert CORE_K_MASS == (1 << 416) * factorial(14)
    ratio = 16
    b_const = 2048
    u_const = 32
    checks = 0
    for b in range(11):
        before, k = book_before_k(b)
        shape_ok = (28 <= k) or (before <= 18 and 7 <= k) or (before <= 12 and 4 <= k)
        assert shape_ok
        for f in (0, 1):
            for c in range(before + 1):
                c_minus_k = max(0, c - k)
                for m in range(15 - f):
                    exp2 = 4 * (c + m + f) + 4 * c_minus_k + 17 * m
                    assert exp2 <= 416
                    tail_div = (16 ** (c + m + f)) * (ratio ** c_minus_k) * ((2 * b_const * u_const) ** m) * factorial(m)
                    assert CORE_K_MASS % tail_div == 0
                    checks += 1
    return checks


def verify_l3_asm_budget() -> tuple[int, int]:
    int_cap = Fraction(4271, 2)
    scaled_int = int((1 << 20) * int_cap)
    l3_target = 2530580843
    assert scaled_int == 2239234048 and scaled_int <= l3_target
    slack = l3_target - scaled_int
    assert slack == 291346795
    assert 257 * 2220768243 == 570737438451 <= 572283269120
    return scaled_int, slack


def main() -> None:
    div_checks = verify_tail_exact()
    scaled_int, slack = verify_l3_asm_budget()
    print(f"RA46_TAILEXACT_OK mass_fact14_ok=1 divisibility_checks={div_checks}")
    print(f"RA46_BUDGET_OK scaled_integrated={scaled_int} target=2530580843 slack={slack} open_l32_premises=1")


if __name__ == "__main__":
    main()
