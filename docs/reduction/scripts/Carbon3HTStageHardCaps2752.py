#!/usr/bin/env python3
"""Numerical and installed-binary recheck of CERT.3.2.6.2-4 table prices, hard
work caps, and defect multipliers in SignLogHTStageAudit2752.md (20477af621).

Loads the actual installed submission signer image:
  - code:    src/SignLogCode2752.lean (8006 words, SHA-256 eb9d8170...)
  - payload: src/SignImage2752.lean   (40960 bytes, SHA-256 e7bd7fd1...)
Executes the three HT frame initializers (HT0, HT1, HT2) in the repository's
pure-Python RV64 interpreter (Uniform2754WorkerThreeSignerSlots.Image) to read
all 4,029 initialized heap frames and root offer counters directly from guest
RAM, verifies leaf-builder HASH counts, double-tip HASH opcodes, Full->Miss
1-pass patches, 256-entry bucket caps, and 14-refusal local exits, and rechecks
every dyadic 2^256 table price, pwL root fee + least-fee minimality, residue-
density absorption margin, and rational defect multiplier.
"""

from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from struct import unpack
import sys
from typing import Dict, List, Tuple


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SRC = ROOT / "src"
sys.path.insert(0, str(HERE))

import Uniform2754WorkerThreeSignerSlots as slots  # noqa: E402


S256 = 1 << 256
S64 = 1 << 64
ZA = 18446798701602677371
ZN = ZA + 24
BUDGET_SIGN = 3744996
RATE_NUM = 10**13 + 29613841
RATE_DEN = 10**13
KH = (1 << 24) // 131  # 128070


def ceil_div(a: int, d: int) -> int:
    return (a + d - 1) // d


def ceil_scaled(num: int, den: int) -> int:
    return ceil_div(num * S256, den)


def mul_ceil(a: int, b: int) -> int:
    return ceil_div(a * b, S256)


def power_nat(num: int, den: int, n: int) -> int:
    if n == 0:
        return S256
    y = ceil_scaled(num, den) if (n & 1) else S256
    x = ceil_scaled(num * num, den * den)
    m = n >> 1
    for _ in range(32):
        if m == 0:
            break
        if m & 1:
            y = mul_ceil(y, x)
        x = mul_ceil(x, x)
        m >>= 1
    assert m == 0
    return y


def power_q(num: int, den: int, n: int) -> Fraction:
    return Fraction(power_nat(num, den, n), S256)


def power_floor_nat(num: int, den: int, n: int) -> int:
    # Certified 2^256-scaled lower bound: power_floor_nat / 2^256 <= (num / den)^n
    if n == 0:
        return S256
    y = (num * S256) // den if (n & 1) else S256
    x = (num * num * S256) // (den * den)
    m = n >> 1
    for _ in range(32):
        if m == 0:
            break
        if m & 1:
            y = (y * x) // S256
        x = (x * x) // S256
        m >>= 1
    assert m == 0
    return y


def power_floor_q(num: int, den: int, n: int) -> Fraction:
    return Fraction(power_floor_nat(num, den, n), S256)


def price_q(blocks: int) -> Fraction:
    return power_q(RATE_NUM, RATE_DEN, blocks)


def mul_floor_s64(a: int, b: int) -> int:
    return (a * b) >> 64


def pw_l(x: int, k: int, n: int) -> int:
    # Alias29.SearchCost.pwL: downward 2^64 binary squaring over k bits
    if k == 0:
        return S64
    r = pw_l(mul_floor_s64(x, x), k - 1, n >> 1)
    return mul_floor_s64(x, r) if (n & 1) else r


# Exact Census rows 1, 2, 3 (HT0, HT1, HT2) from Uniform2752ScreenCensus.lean:
CENSUS = {
    1: {
        "stage": "HT0",
        "target": 396,
        "offers": 898520,
        "installed_offers": 1100000,
        "nx": 3133848225165727269093951078903182,
        "ns": 3133767108444647209476361534146873,
        "screened": 3127270784207558939199338161207618,
        "carries": 55563,
        "multiplier": 11974504509,
        "setup": 570411,
        "fee_n": 46327,
        "hard": 1870411,
        "mod": 124,
        "root_child_cap": 11800,
        "old_child_cap": 10611,
        "bill_R": 25337174523490952110,
        "bill_B": 400509569333462073343259238305859637260,
        "bad_bits": 23,
        "loss": Fraction(1, 1 << 33) + Fraction(1, 1 << 85),
        "ht_n": 512,
        "plain": 12,
        "width": 54,
        "tip_wt": 1,
        # PCs in SignLogCode2752: (builder_pc, cap_pc, seek_pc, full_pc, miss_pc, sub4_pc)
        "pcs": (0x3E08, 0x375C, 0x3954, 0x3BD0, 0x3DFC, 0x3DA8),
    },
    2: {
        "stage": "HT1",
        "target": 434,
        "offers": 1090041,
        "installed_offers": 1090041,
        "nx": 3125430406857011707020086152918290,
        "ns": 3125354490480436377892997946621546,
        "screened": 3124360516055023266339040816760370,
        "carries": 55713,
        "multiplier": 11976707271,
        "setup": 917683,
        "fee_n": 52775,
        "hard": 2210765,
        "mod": 78,
        "root_child_cap": 9270,
        "old_child_cap": 9270,
        "bill_R": 25830405680272032216,
        "bill_B": 400136851291166829720040957402500585900,
        "bad_bits": 28,
        "loss": Fraction(1, 1 << 38) + Fraction(1, 1 << 86),
        "ht_n": 992,
        "plain": 13,
        "width": 43,
        "tip_wt": 2,
        "pcs": (0x491C, 0x4200, 0x4428, 0x46E4, 0x4910, 0x48BC),
    },
    3: {
        "stage": "HT2",
        "target": 397,
        "offers": 1328199,
        "installed_offers": 1328199,
        "nx": 3148529139868753445447607718517575,
        "ns": 3148449763139801128391180769370194,
        "screened": 3141662660077027915844630148661146,
        "carries": 55304,
        "multiplier": 11963683173,
        "setup": 570411,
        "fee_n": 47325,
        "hard": 2100739,
        "mod": 90,
        "root_child_cap": 10988,
        "old_child_cap": 10988,
        "bill_R": 25389238238749050214,
        "bill_B": 402352736876064965182221783139032968220,
        "bad_bits": 34,
        "loss": Fraction(1, 1 << 44) + Fraction(1, 1 << 86),
        "ht_n": 512,
        "plain": 12,
        "width": 54,
        "tip_wt": 2,
        "pcs": (0x5420, 0x4D2C, 0x4F2C, 0x51E8, 0x5414, 0x53C0),
    },
}


def decode_j_offset(word: int) -> int:
    assert (word & 0x7F) == 0x6F
    imm20 = (word >> 31) & 1
    imm10_1 = (word >> 21) & 0x3FF
    imm11 = (word >> 20) & 1
    imm19_12 = (word >> 12) & 0xFF
    val = (imm20 << 20) | (imm19_12 << 12) | (imm11 << 11) | (imm10_1 << 1)
    return val - (1 << 21) if (val & (1 << 20)) else val


def main() -> int:
    # 1. Load installed SignImage2752 payload + SignLogCode2752 instructions:
    vm = slots.Image((SRC / "SignImage2752.lean").read_text())
    code_bytes = slots.literal((SRC / "SignLogCode2752.lean").read_text(), 32)
    code_sha = sha256(code_bytes).hexdigest()
    assert len(code_bytes) == 8006 * 4 == 32024
    assert code_sha == "eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3"
    words = unpack("<8006I", code_bytes)
    vm.ops = words

    def word_at(pc: int) -> int:
        return words[(pc - 4096) // 4]

    # Check global SignLogCode2752 caps:
    # - 15-payment limit at 0x1454: addi x7, x0, 15 = 0x00f00393
    assert word_at(0x1454) == 0x00F00393
    # - Append helper at 0x3C54 loads 256-entry bucket cap: addi x17, x0, 256 = 0x10000893
    helper_slice = [word_at(pc) for pc in range(0x3BD4, 0x3CAC, 4)]
    assert 0x10000893 in helper_slice, "Missing li x17, 256 bucket cap in 0x3BD4..0x3CAC helper"
    # - WOTS screen refusal limit 14 (`sltiu x7, x7, 14` = 0x00e3b393) occurs in all 4 judges:
    sltiu_14_pcs = [4096 + 4 * idx for idx, w in enumerate(words) if w == 0x00E3B393]
    assert len(sltiu_14_pcs) == 4

    # 2. Check rate15 domination: blockRate BUDGET_SIGN < rate15
    assert power_nat(RATE_DEN, RATE_NUM, BUDGET_SIGN) * 65536 < S256

    # 3. Execute installed frame initializers in guest RAM and verify all 3 HT stages:
    total_frames_checked = 0
    for k in (1, 2, 3):
        spec = CENSUS[k]
        builder_pc, cap_pc, seek_pc, full_pc, miss_pc, sub4_pc = spec["pcs"]

        # Verify Full -> Miss unconditional jump (jal x0, miss_pc - full_pc), proving 1-pass only:
        w_full = word_at(full_pc)
        assert (w_full & 0xFFF) == 0x06F  # jal x0, ...
        assert full_pc + decode_j_offset(w_full) == miss_pc

        # Verify status-4 refusal at sub4_pc returns local miss x10 = 0 (not terminal status 4):
        vm.reset()
        vm.x[10] = 4
        vm.x[3] = 0xB2000
        vm.put(0xB2000, 0x12340)
        assert vm.run(sub4_pc, 0x12340) == 0x12340
        assert vm.x[10] == 0

        # Execute installed frame initializer from cap_pc to seek_pc and inspect guest RAM:
        vm.reset()
        vm.x[3] = 0xB2000
        assert vm.run(cap_pc, seek_pc, limit=350000) == seek_pc
        installed_offers = vm.get(0xB2000 + 16, 4)
        assert installed_offers == spec["installed_offers"]

        root_addr = vm.x[6]
        assert root_addr == 0x92040 and vm.x[7] == 0 and vm.x[26] == 0 and vm.x[27] == 131
        # Verify both root-child 128-head bucket tables (512 bytes each) were zeroed:
        for child_off in (64, 128):
            lim_ptr = vm.get(root_addr + child_off + 8, 4)
            assert vm.get(lim_ptr, 512) == 0

        ht_n = int(spec["ht_n"])
        internal_caps_sum = 0
        tip_entries_sum = 0
        unordered_pairs = 0
        root_mod = vm.get(root_addr + 12, 4)
        assert root_mod == spec["mod"]

        for j in range(1, 2 * ht_n):
            f_addr = 0x92000 + 64 * j
            start_p = vm.get(f_addr + 0, 4)
            end_p = vm.get(f_addr + 4, 4)
            lim_p = vm.get(f_addr + 8, 4)
            mod_v = vm.get(f_addr + 12, 4)
            left_p = vm.get(f_addr + 16, 4)
            parent_p = vm.get(f_addr + 20, 4)
            assert start_p == end_p
            cap_j = (lim_p - start_p) // 32
            assert (lim_p - start_p) == 32 * cap_j
            total_frames_checked += 1

            if j == 1:
                assert cap_j == 0 and left_p == 0x92080
                continue
            if j in (2, 3):
                assert cap_j == spec["root_child_cap"]
            if mod_v == 0:
                # Tip node!
                assert left_p == 0 and j >= ht_n
                # Check parent modulus in guest RAM is 1 (crucial for 119-bit reduce on HT1/HT2):
                parent_mod = vm.get(parent_p + 12, 4)
                assert parent_mod == 1
                tip_entries_sum += cap_j
            else:
                assert 1 <= mod_v <= 512 and j < ht_n
                internal_caps_sum += cap_j
            unordered_pairs += cap_j * (cap_j - 1) // 2

        # Verify tip HASH count in installed code segment [seek_pc, full_pc):
        # Between seek_pc and full_pc, `_tip` + `_pair` contain (tip_wt + 1) HASH instructions!
        hash_ops_in_tree = sum(
            1 for pc in range(seek_pc, full_pc, 4) if word_at(pc) == 0x00000073
        )
        assert hash_ops_in_tree == int(spec["tip_wt"]) + 1

        # Verify leaf-builder exact setup HASH count:
        full_groups, rem_leaves = divmod(ht_n, 12)
        prf_hashes = full_groups * 13 + ((rem_leaves + 1) if rem_leaves else 0)
        chains_per_leaf = int(spec["plain"]) + 9
        steps_per_chain = int(spec["width"]) - 1
        wots_hashes = ht_n * chains_per_leaf * steps_per_chain
        assert prf_hashes + wots_hashes == spec["setup"]
        # Confirm 2 HASH instructions inside leaf builder [builder_pc, builder_pc + 0x500):
        builder_end = words.index(0x00008067, (builder_pc - 4096) // 4) * 4 + 4096
        builder_hashes = sum(
            1 for pc in range(builder_pc, builder_end, 4) if word_at(pc) == 0x00000073
        )
        assert builder_hashes == 2  # 1 in `prf` loop + 1 in `mark` chain loop

        # Compare installed 1-pass max HASH blocks and legacy 2-pass max HASH blocks vs hard cap:
        tip_hashes = int(spec["tip_wt"]) * tip_entries_sum
        installed_1pass_max = int(spec["setup"]) + internal_caps_sum + tip_hashes + installed_offers
        legacy_2pass_max = (
            int(spec["setup"]) + 2 * internal_caps_sum + tip_hashes + installed_offers
        )
        hard_cap = int(spec["hard"])
        assert installed_1pass_max < legacy_2pass_max <= hard_cap
        slack_1pass = hard_cap - installed_1pass_max
        slack_2pass = hard_cap - legacy_2pass_max
        if k == 1:
            assert (internal_caps_sum, tip_hashes, installed_1pass_max, legacy_2pass_max) == (
                94128,
                4096,
                1768635,
                1862763,
            )
            assert (slack_1pass, slack_2pass) == (101776, 7648)
        elif k == 2:
            assert (internal_caps_sum, tip_hashes, installed_1pass_max, legacy_2pass_max) == (
                98544,
                5952,
                2112220,
                2210764,
            )
            assert (slack_1pass, slack_2pass) == (98545, 1)
        else:
            assert (internal_caps_sum, tip_hashes, installed_1pass_max, legacy_2pass_max) == (
                96968,
                8192,
                2003770,
                2100738,
            )
            assert (slack_1pass, slack_2pass) == (96969, 1)

        # 4. Recheck root bill B, fee, least-fee minimality, residue-density headroom, & prices:
        assert KH * int(spec["screened"]) == int(spec["bill_B"])
        bill_R = int(spec["bill_R"])
        fee_n = int(spec["fee_n"])
        mult = int(spec["multiplier"])
        lhs_fee = (bill_R + ((1 << 40) + 1)) * (10**10)
        assert lhs_fee <= pw_l(ZA, 16, fee_n) * mult
        assert not (lhs_fee <= pw_l(ZA, 16, fee_n - 1) * mult)

        # Residue density: (1 + 2^-84) * R <= R + 2^40 + 1, plus exact tree resCoords <= 1023*21976
        res_coords = 2 * (internal_caps_sum - 2 * (int(spec["root_child_cap"]) - int(spec["old_child_cap"])))
        assert res_coords <= 1023 * 21976
        density_surcharge = Fraction(bill_R, 1 << 84)
        assert density_surcharge < 1400 and density_surcharge < ((1 << 40) + 1)

        ord_blocks = int(spec["setup"]) + fee_n
        ord_price = price_q(ord_blocks)
        hard_price = price_q(hard_cap)
        ord_lo = power_floor_q(RATE_NUM, RATE_DEN, ord_blocks)
        hard_lo = power_floor_q(RATE_NUM, RATE_DEN, hard_cap)
        assert ord_lo <= ord_price and (ord_price - ord_lo) < Fraction(1, 10**65)
        assert hard_lo <= hard_price and (hard_price - hard_lo) < Fraction(1, 10**65)

        # Geometric retry multiplier check:
        hit_x = Fraction(KH * int(spec["screened"]), 1 << 144)
        rate15 = Fraction(RATE_NUM, RATE_DEN)
        assert rate15 * hit_x <= Fraction(mult, 10**10) * (1 - rate15 * (1 - hit_x))

        # 5. Recheck defect multipliers (stageLoss, stageBucketQ, stageVetoQ, stageBadQ, stageFailQ):
        # Within-list twin union probability <= 2 * unordered_pairs / 2^119 << 2^-86:
        twin_union_upper = Fraction(2 * unordered_pairs, 1 << 119)
        assert twin_union_upper < Fraction(1, 1 << 89)

        m_mod = int(spec["mod"])
        c_cap = int(spec["root_child_cap"])
        bucket_q = (
            Fraction(2 * m_mod, 1)
            * power_q((m_mod + 1) * (1 << 120) + m_mod, m_mod * (1 << 120), c_cap)
            / Fraction(1 << 257, 1)
        )
        nx = int(spec["nx"])
        scr = int(spec["screened"])
        veto_exact = Fraction(nx - scr, nx) ** 14
        veto_q = Fraction(ceil_div((nx - scr) * (10**7), nx), 10**7) ** 14
        assert veto_exact <= veto_q

        bad_q = Fraction(1, 1 << int(spec["bad_bits"]))
        base_q = spec["loss"] + bucket_q + veto_q
        old_miss_q = power_q((1 << 144) - KH * scr, 1 << 144, int(spec["offers"]))
        inst_miss_q = power_q((1 << 144) - KH * scr, 1 << 144, installed_offers)

        # Both old-prefix total defect and installed-limit failure defect fit strictly inside caps:
        assert base_q + old_miss_q < bad_q
        if k == 1:
            fail_q = base_q + inst_miss_q + bad_q / 8192
            assert fail_q < bad_q
            # Note: on HT0, runs succeeding strictly between offer 898,521 and 1,100,000 have
            # non-zero probability ~(1 - x_1)^898520 - (1 - x_1)^1100000 > 9.5e-8 > fail_q,
            # so Good1 in hstage1_of_coupling MUST restrict to the 898,520-offer old prefix!
            late_rescue_lo = (
                power_floor_q((1 << 144) - KH * scr, 1 << 144, 898520) - inst_miss_q
            )
            assert Fraction(9, 10**8) < late_rescue_lo < bad_q
        else:
            # On HT1 and HT2, installed_offers == offers, so total failure probability <= base_q + inst_miss_q < bad_q < bad_q + veto_q!
            assert base_q + inst_miss_q < bad_q < bad_q + veto_q

    assert total_frames_checked == 1023 + 1983 + 1023 == 4029

    print(
        "HTStageHardCaps2752 SOUND: code_sha=eb9d8170 frames=4029/4029 "
        "1pass_max=1768635/2112220/2003770 hard=1870411/2210765/2100739"
    )
    print(
        "slacks_1pass=101776/98545/96969 fees_least=46327/52775/47325 "
        "defects_ok=3/3 ht0_good1_prefix=898520_of_1100000"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
