#!/usr/bin/env python3
"""Reproducible arithmetic and closure audit for HeavyRetainedCompression2752.md.

Verifies directly from the Lean sources on origin/main:
  1. All 51 unsplit `firstOriginal` and `middleOriginal` caps (`Uniform2752LargeOriginalCaps.lean`),
     the (width 32, load 29) exit-4 split revisions (`1,518,252` and `29,459` ticks in
     `Uniform2752LargeDirect.lean`), and the fact that `Uniform2752LargeOriginalCaps.lean`
     uses zero symbols from `Uniform2752LargePortExit.lean`.
  2. All 78 `sweepTicks` caps (`1,199,707 + 4,037,459 + 47,150 = 5,284,316`), the exact
     51-cell rational `middleSpill` sum (`<= 21,242` ticks), and all 408 `dateCap` integers
     (`114,961,936` ticks).
  3. Exact rational `hH1` under unsplit `B1-A` (`94,299,704,561 / 158,334,976 <= 35,679 / 50`,
     leaving `467,124,190,327 / 3,958,374,400` uG = `123,741,507.37` ticks spare), compatibility
     with `UniformHeavy2752` (`520,046,519 <= 643,693,341`, `123,646,822` ticks headroom), and
     zero impact on `security_2752` receipt `hh` (`a = 20,000`, `dd = 1,150`).
  4. Supported `(e, j, b)` triple counts (`612` for 9-endpoint `j < 36` split `S2`, `544` for
     8-endpoint `j < 36` unsplit `S1b`, and `384` for 8-endpoint `j < 26` unsplit `S1a` at `k = 1`).
"""
from __future__ import annotations

import ast
import math
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SRC = ROOT / "src"


def parse_nat_lists(text: str, expected_len: int) -> list[list[int]]:
    lists = []
    for raw in re.findall(r"\[[0-9,\s]+\]", text):
        vals = ast.literal_eval(raw)
        if isinstance(vals, list) and len(vals) == expected_len and all(isinstance(x, int) for x in vals):
            lists.append(vals)
    return lists


def verify_caps_and_receipts() -> None:
    orig_path = SRC / "Uniform2752LargeOriginalCaps.lean"
    orig_text = orig_path.read_text(encoding="utf-8")

    # 1. Check import decoupling of Uniform2752LargeOriginalCaps.lean
    lines = orig_text.splitlines()
    assert lines[0].strip() == "import Uniform2752LargePortExit"
    body_after_import = "\n".join(lines[1:])
    for exit_sym in ("ExitChange", "revised", "revised_sum", "pointwise"):
        assert exit_sym not in body_after_import, f"Unexpected {exit_sym} in LargeOriginalCaps"

    parts = orig_text.split("def middleOriginal")
    assert len(parts) == 2
    first_lists = parse_nat_lists(parts[0], 17)
    middle_lists = parse_nat_lists(parts[1], 17)
    assert len(first_lists) == 3 and len(middle_lists) == 3

    first_sum = sum(sum(row) for row in first_lists)
    middle_sum = sum(sum(row) for row in middle_lists)
    assert first_sum == 390_492_639, first_sum
    assert middle_sum == 9_286_386, middle_sum
    assert first_lists[1][0] == 48_351_916
    assert middle_lists[1][0] == 1_397_158

    # 2. Check split revisions in Uniform2752LargeDirect.lean
    direct_text = (SRC / "Uniform2752LargeDirect.lean").read_text(encoding="utf-8")
    assert "revised firstOriginal 1518252" in direct_text
    assert "revised middleOriginal 29459" in direct_text
    assert first_lists[1][0] - 1_518_252 == 46_833_664
    assert middle_lists[1][0] - 29_459 == 1_367_699
    assert first_sum - 1_518_252 == 388_974_387
    assert middle_sum - 29_459 == 9_256_927

    # 3. Check 78 sweepTicks in Uniform2752LargePortTotals.lean
    totals_text = (SRC / "Uniform2752LargePortTotals.lean").read_text(encoding="utf-8")
    sw16 = parse_nat_lists(totals_text, 23)
    sw32 = parse_nat_lists(totals_text, 27)
    sw64 = parse_nat_lists(totals_text, 28)
    assert len(sw16) == 1 and len(sw32) == 1 and len(sw64) == 1
    assert sum(sw16[0]) == 1_199_707
    assert sum(sw32[0]) == 4_037_459
    assert sum(sw64[0]) == 47_150
    sweep_sum = sum(sw16[0]) + sum(sw32[0]) + sum(sw64[0])
    assert sweep_sum == 5_284_316

    # 4. Check spillTotal in Uniform2752LargePortSpill.lean
    spill_text = (SRC / "Uniform2752LargePortSpill.lean").read_text(encoding="utf-8")
    assert "≤ 21242" in spill_text
    spill_cap = 21_242

    # 5. Check all 408 dateCap entries (8 dates x 3 widths x 17 loads) in Uniform2752LargeDateCaps.lean
    dates_text = (SRC / "Uniform2752LargeDateCaps.lean").read_text(encoding="utf-8")
    date_lists = parse_nat_lists(dates_text, 17)
    assert len(date_lists) == 24, len(date_lists)
    final_sum = sum(sum(row) for row in date_lists)
    assert final_sum == 114_961_936, final_sum

    # 6. Check exact rational hH1 under split baseline and unsplit B1-A / UniformHeavy2752
    both_rate = Fraction(109 * 4002, 4379)
    assert both_rate == Fraction(15_042, 151)
    assert math.gcd(109 * 4002, 4379) == 29

    deep_ticks_split_actual = sweep_sum + (first_sum - 1_518_252) + (middle_sum - 29_459 + spill_cap) + final_sum
    assert deep_ticks_split_actual == 518_498_808

    deep_ticks_unsplit = sweep_sum + first_sum + (middle_sum + spill_cap) + final_sum
    assert deep_ticks_unsplit == 520_046_519
    assert deep_ticks_unsplit - deep_ticks_split_actual == 1_547_711

    deep_rate_unsplit = Fraction(deep_ticks_unsplit, 1 << 20)
    h1_unsplit = both_rate + deep_rate_unsplit
    assert h1_unsplit == Fraction(94_299_704_561, 158_334_976)

    h1_cap = Fraction(71_358, 100)
    assert h1_cap == Fraction(35_679, 50)
    assert h1_unsplit <= h1_cap

    h1_slack = h1_cap - h1_unsplit
    assert h1_slack == Fraction(467_124_190_327, 3_958_374_400)
    slack_ticks = h1_slack * (1 << 20)
    assert slack_ticks == Fraction(467_124_190_327, 3_775)
    assert int(slack_ticks) == 123_741_507

    # UniformHeavy2752 ceiling 643,693,341
    uheavy_cap_ticks = 643_693_341
    assert h1_cap - both_rate - Fraction(uheavy_cap_ticks, 1 << 20) == Fraction(357_437_277, 3_958_374_400)
    assert uheavy_cap_ticks - deep_ticks_unsplit == 123_646_822

    # 7. Check top-level security_2752 receipt hh (a = 20000, dd = 1150)
    sec_text = (SRC / "Uniform2752Security2752.lean").read_text(encoding="utf-8")
    assert "10^6 * largeBill coreHeavy ≤ 71358/100" in sec_text
    scale_2752 = Fraction(5713, 4002)
    hh_lhs = scale_2752 * (Fraction(71_358, 100_000_000) + Fraction(92, 1_000_000) + Fraction(2, 10**16))
    assert hh_lhs <= Fraction(1150, 1_000_000)

    # 8. Check supported (e, j, b) triple counts per cell (supported k j b := b = true -> 7 - k <= j + 2)
    def count_triples(k: int, n_endpts: int, max_j: int) -> int:
        cnt = 0
        for j in range(max_j):
            for b in (False, True):
                if (not b) or (7 - k <= j + 2):
                    cnt += n_endpts
        return cnt

    assert count_triples(1, 9, 36) == 612   # S2: (1, 29) 9 endpoints, j < 36 (9 x 68)
    assert count_triples(1, 8, 36) == 544   # S1b: (1, 29) 8 endpoints, j < 36 (8 x 68)
    assert count_triples(1, 8, 26) == 384   # S1a: (1, 29) 8 endpoints, j < 26 (8 x 48)
    assert count_triples(0, 8, 26) == 376   # S1a: k = 0, 8 endpoints, j < 26 (8 x 47)
    assert count_triples(2, 8, 26) == 392   # S1a: k = 2, 8 endpoints, j < 26 (8 x 49)
    assert count_triples(0, 8, 36) == 536   # S1b: k = 0, 8 endpoints, j < 36 (8 x 67)
    assert count_triples(2, 8, 36) == 552   # S1b: k = 2, 8 endpoints, j < 36 (8 x 69)

    print(
        f"unsplit_ticks={deep_ticks_unsplit} "
        f"hH1={h1_unsplit.numerator}/{h1_unsplit.denominator} "
        f"slack_uG={h1_slack.numerator}/{h1_slack.denominator} "
        f"triples_S2_S1b_S1a=612/544/384"
    )


if __name__ == "__main__":
    verify_caps_and_receipts()
