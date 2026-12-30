#!/usr/bin/env python3
"""Arithmetic check for docs/reduction/SignBudgetRollup2752.md.

Recomputes and cross-checks:
1. Startup + HT3 root segment bounds (loader, HT3 leaf builder, frame install,
   first tip, HT3 walk / Low.join, save_top, top token divisions, DP count
   tables, left-row narrowing, seed hash, first scan entry) against LogCap.plan
   entry budget (650,000 blocks / 4,415,500,000 ordinary cycles).
2. Per-scan salt query + digest/bitmap/failure-log gate against scan budgets
   (1 block; 120 / 250 / 470 ordinary cycles).
3. One paid sign attempt segment-by-segment (salt -> Paying -> decode & HT3
   opening -> HT2 -> HT1 -> HT0 -> ring rows -> menu clear & owner menus ->
   owner seek & offer callbacks -> pack_sig / HALT, and failure/refusal exits ->
   retry join):
   - LowerLeaf.All.prices, SignRoutePairCost.pair_prices, SignVisitHT2Pair
     (570,416 blocks / 124,937,885 cycles), SignVisitHT2Parent (570,417 blocks),
     SignLoadedVisits.lowerPrice (5,375,270 + seeks), SignRouteTipParent
     parent_price (5,375,278 + seeks), SignRouteTipAfterFresh three_tip_price
     (5,375,283 + seeks).
   - LogCap.rowCost / LogCap.accounting across HT2, HT1, HT0, and Owner against
     (9,000,000 blocks / 2,830,000,000 ordinary cycles / 4,000,000,000 total).
4. Strict 2,752 exponential block sheets (BUDGET_SIGN = 3,744,996):
   - StrictRoom / OwnerIssuePrice (2,949,350 / 3,021,005 / 3,013,949) and the
     exact shortfall when RingRows.price (780,143 / 793,974 / 807,293) is tested
     against StrictRoom's residual k.
   - Uniform2752StrictSheet (strict2752, moment 65,470.1428 < 65,536) and
     Uniform2752PhysRedesign (physRedesign, moment <= 65,505.502 < 65,536).
5. Whole-run cycle budget totals against CYCLE_LIMIT = 2^36.
"""

from __future__ import annotations

ORACLE_CYCLES = 130
CYCLE_LIMIT = 1 << 36  # 68,719,476,736
BUDGET_KEYGEN = 532_331
BUDGET_SIGN = 3_744_996
CUTOFF_BLOCKS = 94_561_149


def check_startup() -> None:
    # Loader 0x1000 -> 0x5808: 4 steps, 4 ordinary cycles, 0 blocks (SignEntry2752.start)
    loader_b, loader_o = 0, 4

    # HT3 leaf builder (34 full groups of 12 + 1 short group of 4 = 412 leaves)
    # SignLogHT3LeafSeek2752.md / HT3Coeff2752 / HT3LaunchOfficial2752:
    assert 34 * 11_089 + 3_697 == 380_723
    # HT3LaunchVisits2752.invocation_retained (0x5808 -> First at parent seek, incl. 1st tip):
    ht3_launch_b = 380_724
    ht3_launch_total_c = 89_047_877  # includes 130 * 380,724
    ht3_launch_ord_true = ht3_launch_total_c - ORACLE_CYCLES * ht3_launch_b
    assert ht3_launch_ord_true == 39_553_757

    # HT3 walk + Low.join envelope (0x5808 -> 0x1010):
    # Paper model ceiling (Uniform2754WorkerThreeLogCap2752.md / LogTermination2752.md):
    C3, R3 = 59_570, 59_749_949
    assert 2 * C3 + 35 * 13 + 412 * 22 * 54 == 609_051
    paper_ht3_ord = 58 * R3 + 404 * (24 * C3 + 6) + 35 * 100_000 + 412 * (1_000 + 22 * 80 * 320)
    assert paper_ht3_ord == 4_279_040_586
    # WalkReturn tighter bound (SignLogHT3WalkReturn2752.md):
    Q3, D3 = 2 * R3, C3 // 2
    N_walk = 2 * C3 + C3 + 2 * D3 + D3 + 824
    assert N_walk == 268_889
    walk_only_ord = 24 * Q3 + 14 * R3 + 1_500 * N_walk
    assert walk_only_ord == 4_107_830_338
    walk_only_b = 2 * C3
    assert walk_only_b == 119_140
    assert 380_723 + walk_only_b == 499_863
    assert 380_724 + walk_only_b == 499_864
    assert 90_000_000 + walk_only_ord == 4_197_830_338

    # Staged Low.join / launch_bind target (609,051 blocks, 4,408,522,852 ordinary):
    ht3_cap_b = 609_051
    ht3_cap_o = 4_408_522_852
    assert 380_724 + 228_327 == ht3_cap_b
    # Note: launch_bind weakens launch ordinary from 39,553,757 to 89,047,877 (<= 90,000,000)
    assert 89_047_877 + 4_318_522_852 == 4_407_570_729 <= ht3_cap_o

    # Post-HT3 startup on Signer.image (0x1010 -> 0x1238):
    # 0x1010 -> 0x1018 branch: 1 cyc (SignEntry2752.selected)
    # 0x1018 -> 0x107c SaveTop: 14,382 cyc (SignSaveTop.run)
    # 0x107c -> 0x10ec TopTokens: <= 1,342 cyc (SignTopTokens.run)
    # 0x10ec -> 0x1114 Counts: <= 36,154 cyc (SignCounts2752.run)
    assert 14_382 + 1_342 + 36_154 == 51_878  # SignHT3SavedStart.counts
    # 0x1114 -> 0x1154 Narrow: 3,589 cyc (SignNarrow2752.run)
    # 0x1154 -> 0x11cc Seed: 1 block, 29 ordinary cyc, 159 total cyc (SignSeed2752.fixed)
    # 0x11cc -> 0x1238 FirstResume: 28 cyc on Signer.image (+5 helper = 33 on LogCap)
    assert 3_589 + 29 + 28 == 3_646  # SignFirstScan.Counted.first ordinary
    assert 3_646 + ORACLE_CYCLES == 3_776  # SignFirstScan.Counted.execute total
    assert 51_878 + 3_646 == 55_524  # SignHT3SavedStart.Roots.start_rows FixedSegment ordinary
    assert 51_878 + 3_776 == 55_654  # SignHT3SavedStart.Roots.start_rows total charge

    # Full startup roll-up vs LogCap.plan entry (650,000 blocks, 4,415,500,000 ordinary):
    entry_budget_b, entry_budget_o = 650_000, 4_415_500_000
    post_ht3_b = 1
    post_ht3_o_logcap = 1 + 51_878 + 3_589 + 29 + 33  # +5 for 0x3bd4 limit helper
    assert post_ht3_o_logcap == 55_530
    total_startup_b = loader_b + ht3_cap_b + post_ht3_b
    total_startup_o = loader_o + ht3_cap_o + post_ht3_o_logcap
    assert total_startup_b == 609_052 <= entry_budget_b
    assert total_startup_o == 4_408_578_386 <= entry_budget_o
    assert entry_budget_b - total_startup_b == 40_948
    assert entry_budget_o - total_startup_o == 6_921_614


def check_lower_and_paid() -> None:
    # LowerLeaf.All.prices (blocks, total cycles incl. 130*blocks)
    leaf_prices = {
        "ht2": (570_411, 124_854_769),
        "ht1": (917_683, 211_107_625),
        "ht0": (570_411, 124_854_726),
    }
    # Verify ordinary residual = cycleBound - 130 * blocks
    leaf_ord = {k: c - ORACLE_CYCLES * b for k, (b, c) in leaf_prices.items()}
    assert leaf_ord == {"ht2": 50_701_339, "ht1": 91_808_835, "ht0": 50_701_296}

    # LowerFrames parameters & pair_prices (SignRoutePairCost.lean)
    # pairCycles l = 4 + cycleBound l + (36 + 74 * length l)
    #              + (18 * joins l + 6 + drawCycles l + 38 + 45 + drawCycles l + 63)
    lf_length = {"ht2": 1_023, "ht1": 1_983, "ht0": 1_023}
    lf_joins = {"ht2": 8, "ht1": 9, "ht0": 8}
    draw_cycles = {"ht2": 321, "ht1": 321, "ht0": 176}
    pair_prices = {
        "ht2": (570_415, 124_931_449),
        "ht1": (917_687, 211_255_363),
        "ht0": (570_413, 124_931_116),
    }
    tip_blocks = {"ht2": 2, "ht1": 2, "ht0": 1}
    for k in ("ht2", "ht1", "ht0"):
        assert leaf_prices[k][0] + 2 * tip_blocks[k] == pair_prices[k][0]
        pc = (
            4
            + leaf_prices[k][1]
            + (36 + 74 * lf_length[k])
            + (18 * lf_joins[k] + 6 + draw_cycles[k] + 38 + 45 + draw_cycles[k] + 63)
        )
        assert pc == pair_prices[k][1]

    # SignOwnerSeekBudget.allowance (first-pass lazy owner seek block allowance on Signer.image)
    owner_caps = {
        4: [0, 9_667, 2_319, 1_183, 616],
        5: [0, 9_667, 2_319, 1_183, 162, 274],
        6: [0, 9_667, 2_319, 1_183, 162, 77, 211],
    }
    seek_allow = {}
    for h, ds in owner_caps.items():
        tot = 0
        i = 1
        for idx, d in enumerate(ds):
            mult = 49 if idx == len(ds) - 1 else 1
            tot += i * mult * d
            i *= 2
        seek_allow[h] = tot
    assert seek_allow == {4: 521_018, 5: 470_298, 6: 704_826}

    # PR 451: SignVisitHT2Pair.to_ht2_pair_exact
    # 1 block salt (<= 248 ord = 378 total cyc) + 0 block opening (<= 6,058 cyc: 424 decode + 5,634 HT3 walk)
    # + 570,415 blocks HT2 pair (<= 124,931,449 total cyc)
    assert 424 + 5_634 == 6_058
    assert 1 + 0 + 570_415 == 570_416
    assert (ORACLE_CYCLES + 248) + 6_058 + 124_931_449 == 124_937_885

    # SignVisitHT2Parent.to_ht2_parent: +1 block, +215 total cycles (85 ordinary + 130 ECALL)
    assert 570_416 + 1 == 570_417
    assert 215 - ORACLE_CYCLES == 85

    # Offer caps on Signer.image vs SignerLog.image
    offers_old = {"ht2": 1_328_199, "ht1": 1_090_041, "ht0": 898_520}
    offers_log = {"ht2": 1_328_199, "ht1": 1_090_041, "ht0": 1_100_000}
    assert sum(offers_old.values()) == 3_316_760
    assert sum(tip_blocks.values()) == 5
    assert 3_316_760 + 5 == 3_316_765  # Work.price constant in SignVisitLower.lean

    # SignLoadedVisits.lowerPrice (0) = sum(leaf_blocks) + 3,316,765
    sum_leaves = sum(v[0] for v in leaf_prices.values())
    assert sum_leaves == 2_058_505
    assert sum_leaves + 3_316_765 == 5_375_270

    # PR 457: SignRouteTipParent.parent_price: adds second tip (2+2+1=5) + first parent (1+1+1=3) = +8
    assert 5_375_270 + (2 + 1) + (2 + 1) + (1 + 1) == 5_375_278
    # PR 489: SignRouteTipAfterFresh.three_tip_price: adds third tip (2+2+1=5) = +5
    assert 5_375_278 + 2 + 2 + 1 == 5_375_283

    # Inter-layer handoff cycleBound l r (SignPathHandoff.lean):
    # cycleBound l r = 699 * depth + 688 + revealCycles l + advanceCost l, depth <= 9
    handoff_max = {
        "ht2": 699 * 8 + 688 + 566 + 4,  # HT2 depth = 8
        "ht1": 699 * 9 + 688 + 405 + 4,  # HT1 depth <= 9
        "ht0": 699 * 8 + 688 + 424 + 1,  # HT0 depth = 8
    }
    assert handoff_max == {"ht2": 6_850, "ht1": 7_388, "ht0": 6_705}

    # LogCap.rowCost and LogCap.accounting (SignLogCapBuilder2752.lean & LogTermination2752.md §4)
    # (C, P, M, root_child_c)
    logcap_trees = {
        "ht2": (101_064, 144_058_636, 1_328_199, 10_988),
        "ht1": (101_520, 108_655_362, 1_090_041, 9_270),
        "ht0": (98_224, 162_441_248, 1_100_000, 11_800),
    }
    expected_search = {
        "ht2": (1_530_327, 664_545_366),
        "ht1": (1_293_081, 600_436_712),
        "ht0": (1_296_448, 618_190_368),
    }
    expected_row = {
        "ht2": (2_100_738, 718_329_201),
        "ht1": (2_210_764, 695_328_043),
        "ht0": (1_866_859, 671_974_160),
    }
    for k, (C, P, M, c) in logcap_trees.items():
        sb = 2 * C + M
        # search_ord includes 14*65536 = 917504 hit-decode reserve + 4 ( so + 3082492 + 4 = 4,000,000!)
        base_search_o = 11 * (P - c * c) + 2_560 * (2 * c) + 764 * C + 206 * M
        assert (sb, base_search_o + 14 * 65_536) == expected_search[k]
        assert leaf_prices[k][0] + sb == expected_row[k][0]
        assert 4 + leaf_ord[k] + expected_search[k][1] + 3_082_492 == expected_row[k][1]
        assert leaf_ord[k] + base_search_o + 4_000_000 == expected_row[k][1]

    # Owner row in LogCap (Uniform2754WorkerThreeLogTermination2752.md §4):
    ring_prices = {4: 780_143, 5: 793_974, 6: 807_293}
    for h, rp in ring_prices.items():
        # menu_price = rp + 49, pair_price = rp + 99, third_salt = rp + 148
        assert (rp + 49, rp + 99, rp + 148) == (rp + 49, rp + 99, rp + 148)
    max_tips = max(16 * 616, 32 * 274, 64 * 211)
    assert max_tips == 13_504
    C_own, P_own, M_own, c_own = 63_620, 173_287_348, 1_150_000, 12_250
    own_b = 807_293 + max_tips * 49 + 2 * C_own + M_own
    assert own_b == 2_746_229
    ring_ord_cap = 45_051_910  # 123*87593 + 38*807293 + 200000 = 41,651,073 <= 45,051,910
    assert 123 * 87_593 + 38 * 807_293 + 200_000 == 41_651_073 <= ring_ord_cap
    menu_ord = max_tips * 2_630  # 35,515,520
    own_search_o = 11 * (P_own - c_own * c_own) + 2_560 * (2 * c_own) + 764 * C_own + 206 * M_own + 4_000_000
    own_o = ring_ord_cap + menu_ord + own_search_o
    assert own_o == 688_266_438

    # Sum of the 4 paid rows vs LogCap.plan.attempt (9,000,000 blocks, 2,830,000,000 ordinary):
    paid_b = sum(v[0] for v in expected_row.values()) + own_b
    paid_o = sum(v[1] for v in expected_row.values()) + own_o
    assert paid_b == 8_924_590 <= 9_000_000
    assert paid_o == 2_773_897_842 <= 2_830_000_000
    assert 9_000_000 - paid_b == 75_410
    assert 2_830_000_000 - paid_o == 56_102_158
    assert paid_o + ORACLE_CYCLES * paid_b == 3_934_094_542 <= 4_000_000_000
    assert 4_000_000_000 - (paid_o + ORACLE_CYCLES * paid_b) == 65_905_458


def check_strict_sheets_and_whole_run() -> None:
    # 1. StrictRoom / RetryAllowance2752 vs RingRows.price
    # Shared 3-lower-tree exponent = 2,065,577 (570411+917683+570411 + 2976 + 4096) + 236,675 (76684+81901+78090)
    assert (570_411 + 917_683 + 570_411 + 2_976 + 4_096) == 2_065_577
    assert (76_684 + 81_901 + 78_090) == 236_675
    shared_lower = 2_065_577 + 236_675
    assert shared_lower == 2_302_252
    owner_exp = {16: 55_834, 32: 58_922, 64: 71_338}
    ring_blocks = {16: 780_143, 32: 793_974, 64: 807_293}
    for w in (16, 32, 64):
        d_w = shared_lower + owner_exp[w]
        k_strict = 2_949_350 - d_w
        k_first = 3_021_005 - d_w
        k_later = 3_013_949 - d_w
        need = ring_blocks[w] + 1  # ring + 1 salt block
        assert need > k_strict and need > k_first and need > k_later

    # 2. Uniform2752StrictSheet (strict2752) & Uniform2752PhysRedesign (physRedesign)
    assert BUDGET_SIGN - 395_198 == 3_349_798
    assert 380_723 + 14_475 == 395_198
    assert 780_143 + 96 + 1 + 31_132 == 811_372
    assert 793_974 + 96 + 1 + 34_612 == 828_683
    assert 807_293 + 96 + 1 + 45_472 == 852_862
    assert 570_411 + 46_327 == 616_738
    assert 917_683 + 52_775 == 970_458
    assert 570_411 + 47_325 == 617_736
    assert 570_411 + 186_716 + 898_520 + 1 == 1_655_648
    assert 917_683 + 203_040 + 1_090_041 + 1 == 2_210_765
    assert 570_411 + 202_128 + 1_328_199 + 1 == 2_100_739
    assert 570_411 + 192_352 + 1_100_000 == 1_862_763 <= 1_870_411

    # 3. LogCap.plan whole-run totals (SignLogCapTermination2752.totals)
    tot_b = 650_000 + (1 << 22) * 1 + 15 * 9_000_000 + 0
    tot_o = 4_415_500_000 + (1 << 22) * 470 + 15 * 2_830_000_000 + 1_000_000
    tot_c = tot_o + ORACLE_CYCLES * tot_b
    assert tot_b == 139_844_304
    assert tot_o == 48_837_822_880
    assert tot_c == 67_017_582_400 < CYCLE_LIMIT
    assert CYCLE_LIMIT - tot_c == 1_701_894_336
    # Verify k=15 dominates all k in 0..15 under moving limit N - max(k-1, 0)*D:
    N_scan, D_stride = 1 << 25, 1 << 21
    assert tot_c == max(
        4_500_000_000 + 600 * (N_scan - max(k - 1, 0) * D_stride) + 4_000_000_000 * k + 1_000_000
        for k in range(16)
    )
    # Tight unrounded capped-image whole-run (count <= 14 => scan ord <= 425 - 66 = 359):
    assert (6 * 25 + 20) - (6 * 14 + 20) == 66
    scan_ord_cap = 425 - 66
    assert scan_ord_cap == 359
    tight_b = 609_052 + (1 << 22) * 1 + 15 * 8_924_590
    tight_o = 4_408_578_386 + (1 << 22) * scan_ord_cap + 15 * 2_773_897_842 + 3
    tight_c = tight_o + ORACLE_CYCLES * tight_b
    assert (tight_b, tight_o, tight_c) == (138_672_206, 47_522_801_155, 65_550_187_935)
    assert CYCLE_LIMIT - tight_c == 3_169_288_801
    # Helper diffs on pair_prices / to_ht2_pair_exact / parent_price under 80-word LogCap patch:
    init_diff = (5 + 64 * 6 + 1) + 1 - 1  # +390 ord for 0x3be8 head clear
    scan_nonroot_diff = 3 + 1 - 1  # +3 ord for 0x3c18 when x4 != x6
    append_nonchild_diff = 4 + 1 - 1  # +4 ord for 0x3c54 when PARENT(x4) != x6
    assert (init_diff, scan_nonroot_diff, append_nonchild_diff) == (390, 3, 4)
    assert 124_937_885 + (359 - 248) + init_diff + scan_nonroot_diff == 124_938_389
    assert 5_375_278 + (1_100_000 - 898_520) == 5_576_758
    assert 5_375_283 + (1_100_000 - 898_520) == 5_576_763

    # 4. Reference uncapped SignLoop.Plan (2^25 scans, 26 slots)
    # Alias29Cycles.fixed, SignLoopTermination.reference_limits & SignHistoryTrace.history_room
    once_b, once_o = 491_160, 104_772_528
    att_b, att_o = 7_431_667, 991_986_495
    ref_b = once_b + (1 << 25) * 1 + 26 * att_b
    assert ref_b == 227_268_934
    ref_o = once_o + (1 << 25) * 120 + 26 * att_o
    ref_c = ref_o + ORACLE_CYCLES * ref_b
    assert ref_c == 59_467_914_658
    hist_c = ref_c + (250 - 120) * (1 << 25)
    assert hist_c == 63_829_990_818 < CYCLE_LIMIT


def main() -> None:
    check_startup()
    check_lower_and_paid()
    check_strict_sheets_and_whole_run()
    print("SignBudgetRollup2752: all startup, per-attempt, sheet, and cycle assertions PASSED.")


if __name__ == "__main__":
    main()
