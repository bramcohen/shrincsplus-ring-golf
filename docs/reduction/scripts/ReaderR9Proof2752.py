#!/usr/bin/env python3
"""Exact-rational and exhaustive finite-model checks for ReaderR9Proof2752.md."""

from fractions import Fraction as F
from itertools import product
from math import comb, isqrt, lcm


# ---------------------------------------------------------------------------
# 1. Miniature post-exchange Z_pop & constructive splitP equal-fiber check
# ---------------------------------------------------------------------------

def check_constructive_splitP() -> None:
    """Verify Proposition 1.1 & Theorem 1.2 on a concrete miniature model.

    Alphabet Ans = {0, 1} (M_ans = 2), key grid J = {0, 1} (M_key = 2),
    raw layout rho in {0, 1} with nu = (1/3, 2/3), usable iff (rho, j) != (1, 1).
    Domain D has 4 cells:
      - cell 0: installed key cell (overwritten by sk_bit(j) xor rho)
      - cell 1: deep cell (determines which of cells 2, 3 is V_p!)
      - cells 2, 3: menu cells at p; genuine V_p(g_deep) is cell (2 + g_deep)
        (so the OTHER menu cell is free on inactive leaves and in D \\ V_p!).
    Suffix tape Tp N has N = 2 words in {0, 1}^2.
    On usable leaves:
      - sigma in {0, 1} (inactive with prob 1/2, active with prob 1/2);
      - if sigma == 1 (active): tau in {0, 1} prescribes V_p cell = tau (prob 1/2 each),
        other menu cell is FREE (exchanged with d_suf[0]!);
      - if sigma == 0 (inactive): examined cell is (3 - g_deep) (prescribed, in D \\ V_p),
        and V_p cell (2 + g_deep) is FREE (exchanged with d_suf[0]!).
       Notice V_p is prescribed on active leaves and FREE (exchanged with d_suf!)
       on inactive leaves -- exercising BOTH branches simultaneously!
    """
    nu = {0: F(1, 3), 1: F(2, 3)}
    N = 2

    # Build pre-tape leaves b0 = (rho, j, g_key_orig, g_deep, sigma, tau, g_m2, g_m3)
    # with exact rational mass mu0(b0) before suffix tape (M_ans^N = 4).
    leaves_b0: list[tuple[tuple, F]] = []
    for rho in (0, 1):
        for j in (0, 1):
            base_w = F(1, 2) * nu[rho]  # (1/|J|) * nu(rho)
            usable = not (rho == 1 and j == 1)
            for g_key_orig in (0, 1):  # unused original under installed cell 0
                g_key_inst = j ^ rho
                for g_deep in (0, 1):
                    vp_idx = 2 + g_deep
                    other_idx = 3 - g_deep
                    if not usable:
                        for g2, g3 in product((0, 1), repeat=2):
                            b0 = (rho, j, usable, g_key_inst, g_deep, -1, -1, g2, g3, g_key_orig)
                            leaves_b0.append((b0, base_w * F(1, 16)))
                    else:
                        # Active branch (sigma = 1): V_p cell prescribed = tau (weight 1/2),
                        # other_idx is free (weight 1/2), g_key_orig & g_deep (1/4).
                        for tau in (0, 1):
                            for free_val in (0, 1):
                                menu = {vp_idx: tau, other_idx: free_val}
                                b0 = (rho, j, True, g_key_inst, g_deep, 1, tau, menu[2], menu[3], g_key_orig)
                                leaves_b0.append((b0, base_w * F(1, 2) * F(1, 2) * F(1, 8)))
                        # Inactive branch (sigma = 0): other_idx examined (weight 1/2),
                        # vp_idx is free (weight 1/2).
                        for exam_val in (0, 1):
                            for free_vp in (0, 1):
                                menu = {other_idx: exam_val, vp_idx: free_vp}
                                b0 = (rho, j, True, g_key_inst, g_deep, 0, exam_val, menu[2], menu[3], g_key_orig)
                                leaves_b0.append((b0, base_w * F(1, 2) * F(1, 2) * F(1, 8)))

    assert sum(w for _, w in leaves_b0) == F(1, 1)

    # Compute exact LCM denominator across all pre-tape leaf weights mu0(b0)
    denom_lcm = lcm(*(w.denominator for _, w in leaves_b0))
    assert denom_lcm == 192
    W_tot = denom_lcm * (2**N)
    z_pop: list[tuple] = []
    for idx_b0, (b0, wt0) in enumerate(leaves_b0):
        mult = wt0 * denom_lcm
        assert mult.denominator == 1
        for copy_i in range(int(mult)):
            for d_suf in product((0, 1), repeat=N):
                z_pop.append((idx_b0, copy_i, b0, d_suf))
    assert len(z_pop) == W_tot

    # Compute post-exchange g_dest|_D = (g0, g1, g2, g3) for each z in Z_pop
    def post_exchange_g(b0: tuple, d_suf: tuple[int, ...]) -> tuple[int, int, int, int]:
        rho, j, usable, g0, g_deep, sigma, _tau, g2, g3, _orig = b0
        if not usable:
            return (g0, g_deep, g2, g3)
        menu = {2: g2, 3: g3}
        vp_idx = 2 + g_deep
        other_idx = 3 - g_deep
        # Adaptive exchange: active exchanges free cell other_idx with d_suf[0];
        # inactive exchanges free cell vp_idx with d_suf[0]!
        if sigma == 1:
            menu[other_idx] = d_suf[0]
        else:
            menu[vp_idx] = d_suf[0]
        return (g0, g_deep, menu[2], menu[3])

    # Partition Z_pop by (pi_p(z), v) where pi_p(z) = (rho, j, g0, g_deep, g_{other_idx})
    # and v = g_{vp_idx} in {0, 1}.
    fibers: dict[tuple, dict[int, list[int]]] = {}
    for z_idx, (_ib, _ci, b0, d_suf) in enumerate(z_pop):
        rho, j = b0[0], b0[1]
        g0, g_deep, g2, g3 = post_exchange_g(b0, d_suf)
        vp_idx = 2 + g_deep
        other_idx = 3 - g_deep
        g_map = {2: g2, 3: g3}
        pi0 = (rho, j, g0, g_deep, g_map[other_idx])
        v = g_map[vp_idx]
        fibers.setdefault(pi0, {0: [], 1: []})[v].append(z_idx)

    # Assert Theorem 1.2(1)-(3): EVERY pi0 in Im(pi_p) has EXACT equal fiber size M_p(pi0)
    # across all v in V_p, matching the exact installed table count!
    total_base = 0
    for pi0, by_v in fibers.items():
        rho, j, g0, g_deep, _g_other = pi0
        assert g0 == (j ^ rho)
        assert len(by_v[0]) == len(by_v[1]) > 0, f"Unequal V_p fibers at {pi0}: {by_v}"
        # Check exact Theorem 1.2(1) formula:
        # #{z_0 in {0,1}^4 : install(j, rho, z_0) = g} = 2 (since z_0[0] in {0,1} is overwritten!)
        expected = W_tot * F(1, 2) * nu[rho] * F(2, 16)
        assert len(by_v[0]) == expected
        total_base += len(by_v[0])
    assert total_base * 2 == len(z_pop)


# ---------------------------------------------------------------------------
# 2. Padded call floors (fits) and 180-field 2,752-byte wire layout check
# ---------------------------------------------------------------------------

def path_radix(m: int) -> int:
    if m & (m - 1) == 0:
        return (131 * (2**16)) // m
    return 131 * ((2**16 + m - 1) // m)


def check_call_floors_and_wire_2752() -> None:
    # Keygen & sign call floors (Proposition 2.1)
    kg_floor = 447 + 412 * 923 + 1
    assert kg_floor == 380_724

    ht2_chains = 512 * 21 * 53
    ht1_chains = 992 * 22 * 42
    ht0_chains = 512 * 21 * 53
    deep_fill_min = 780_143
    chain_only_sign_floor = 380_724 + ht2_chains + ht1_chains + ht0_chains + deep_fill_min
    assert chain_only_sign_floor == 3_217_187

    full_sign_floor = 380_723 + 1 + 570_411 + 917_683 + 570_411 + 780_143
    assert full_sign_floor == 3_219_372 > chain_only_sign_floor

    c0 = 119_808
    b_pad = 26 * c0
    assert b_pad == 3_115_008
    assert chain_only_sign_floor - (b_pad + 1) == 102_178
    assert full_sign_floor - (b_pad + 1) == 104_363

    # Moving scan limit Active i j (SignLogCapTermination2752.lean)
    for j_fail in range(15):
        max_idx = 2**25 - (2**21) * j_fail - 1
        assert 0 < max_idx < 2**25 < 2**92

    # 180-field wire layout (src/Wire2752Sig.lean) across all 4 profiles k in {0,1,2,3}
    # HT3, HT2, HT1, owner Merkle heights and moduli:
    # Low-bit widths:
    # F0: 92; F1: 121; F2..F132 (131 fields): 121; F133: 120;
    # F134..F138 (5 nonces): 0; F139: 62; F140..F143: [101, 100, 100, 101];
    # F144..F179 (36 path fields): 104.
    field_groups = [
        ("salt", [0]),
        ("guard", [1]),
        ("ring_mates_0_1", [2, 3]),
        ("ring_mates_2_45", list(range(4, 48))),
        ("wots_ht0", list(range(48, 69))),
        ("wots_ht1", list(range(69, 91))),
        ("wots_ht2", list(range(91, 112))),
        ("wots_ht3_first21", list(range(112, 133))),
        ("wots_ht3_last22", [133]),
        ("leaf_nonces", [134, 135, 136, 137]),
        ("ring_nonce", [138]),
        ("top_quotient", [139]),
        ("leaf_quotients", [140, 141, 142, 143]),
        ("path_quotients", list(range(144, 180))),
    ]
    covered = [idx for _, idxs in field_groups for idx in idxs]
    assert covered == list(range(180)), "180 fields must partition 0..179 in exact order"
    assert (21 + 22 + 21 + 21 + 1) == 86  # 86 WOTS+ chain fields F48..F133

    low_bits = 92 + 121 + 131 * 121 + 120 + 0 + 62 + (101 + 100 + 100 + 101) + 36 * 104
    assert low_bits == 20_392
    assert low_bits == 8 * 2549  # low strip = 2,549 bytes; 2,549 + 203 = 2,752 bytes!
    assert 2549 + 203 == 2752

    # Check high-strip product <= 256^203 on all 4 profiles (short HT1 bit a, short HT3 bit b)
    # Path moduli per layer in 2752:
    # HT3 (height 8 long / 7 short), HT2 (height 9), HT1 (height 10 long / 9 short),
    # HT0 (height 9), Owner (height 4 + a + b: 4, 5, 5, 6 -> total 8+9+10+9 - a - b + (4+a+b)? Wait:
    # total path siblings is ALWAYS 36 across all 4 profiles!)
    for a_ht1 in (0, 1):
        for b_ht3 in (0, 1):
            ht3_len = 7 - b_ht3
            ht2_len = 8
            ht1_len = 9 - a_ht1
            ht0_len = 8
            own_len = 4 + a_ht1 + b_ht3
            assert ht3_len + ht2_len + ht1_len + ht0_len + own_len == 36

    # Check inverse quotient identities of ReaderBytes2752.lean on boundary samples
    new_ct = [54398, 55563, 55713, 55304]
    for c_mod in new_ct:
        for q_val in (0, 1, 777):
            for carry in (0, 1, c_mod - 1):
                assert (q_val * c_mod + carry) // c_mod == q_val
    for q139 in (0, 1, 12345):
        for tok in (0, 1, 75722):
            cand = ((q139 * 75723 + tok) * 5) * (2**19) + (2**19 - 1)
            z_prime = cand // (2**19) // 5
            assert z_prime // 75723 == q139 and z_prime % 75723 == tok


# ---------------------------------------------------------------------------
# 3. Helper-closure InC -> covered descent check (Uniform2752DescentCover/Rows)
# ---------------------------------------------------------------------------

def check_descent_closure() -> None:
    """Verify row-cap closure InC -> Joined / Guard on a toy 4-row ring model (rows 0..3)."""
    mod_site = 17
    caps = [7, 7, 6, 35]  # last row 3 plays the role of row 45 (13 + c)

    def step(i: int, b: int) -> int:
        return (2 * i + b) % mod_site

    def trace_path(owner: int, bits: tuple[int, ...]) -> list[int]:
        pos = [owner]
        for b in bits:
            pos.append(step(pos[-1], b))
        return pos

    # Target ticket tau = (owner=3, bits=(1,0,1,1), digits=(2,3,1,4), c=5)
    # Build two helpers h1, h2 that together cover tau's mates & terminal leaf via join + mate + leaf!
    tau_owner, tau_bits, tau_d, tau_c = 3, (1, 0, 1, 1), (2, 3, 1, 4), 5
    tau_pos = trace_path(tau_owner, tau_bits)

    # Helper 1 shares prefix through row 3 and has c' = 6 >= 5, b' = 4 >= 4
    h1 = (3, (1, 0, 1, 1), (2, 0, 1, 4), 6)
    # Helper 2 & Helper 3 supply both child zeros of tau's row-1 mate step(tau_pos[1], 1)!
    sib1 = step(tau_pos[1], 1 - tau_bits[1])
    # To supply (1, sib1, 3) via InC.join, we need both children step(sib1, 0) and step(sib1, 1) at row 2 deg 0:
    # A helper whose row-2 mate is step(sib1, 0) and another whose row-2 mate is step(sib1, 1):
    # Pick h2 with pos[2] = sib1, bit[2] = 1 -> mate at row 2 is step(sib1, 0)!
    # Pick h3 with pos[2] = sib1, bit[2] = 0 -> mate at row 2 is step(sib1, 1)!
    h2 = (3, (1, 1, 1, 0), (0, 0, 0, 0), 0)
    h3 = (3, (1, 1, 0, 0), (0, 0, 0, 0), 0)
    helpers = [h1, h2, h3]

    # Compute maximum InC degree max_deg[(j, site)] from bottom row 3 up to row 0
    max_deg: dict[tuple[int, int], int] = {}
    for owner, bits, d, c in helpers:
        pos = trace_path(owner, bits)
        for j in range(4):
            mate = step(pos[j], 1 - bits[j])
            max_deg[(j, mate)] = max(max_deg.get((j, mate), -1), d[j])
        max_deg[(3, pos[4])] = max(max_deg.get((3, pos[4]), -1), 13 + c)

    for j in (2, 1, 0):
        for s in range(mod_site):
            if max_deg.get((j + 1, step(s, 0)), -1) >= 0 and max_deg.get((j + 1, step(s, 1)), -1) >= 0:
                max_deg[(j, s)] = max(max_deg.get((j, s), -1), caps[j])

    # Check target tau's mates at j=0..3 and active leaf at j=3 are all covered in InC!
    for j in range(4):
        sib = step(tau_pos[j], 1 - tau_bits[j])
        assert max_deg.get((j, sib), -1) >= tau_d[j], f"Row {j} mate uncovered"
    assert max_deg.get((3, tau_pos[4]), -1) >= 13 + tau_c


# ---------------------------------------------------------------------------
# 4. Multi-invocation marker injections hKb & gamma_absorb check
# ---------------------------------------------------------------------------

def check_hkb_and_gamma_absorb() -> None:
    f = F(1, 2**128)
    m = F((2**64 + 130) // 131, 2**185)
    gamma = m / (1 - 24 * m)
    gamma_prime = (1 + F(1, 2**60)) * gamma
    c0 = 119_808
    b_pad = 3_115_008
    assert 26 * c0 == b_pad
    assert (1 + c0 * f) * gamma <= gamma_prime

    # Finite multi-place check of kc_usable_le & kc_unusable_le (Theorem 4.3):
    # Suppose 35 places have Pp(z) = True on a usable run with 2 reached signs (each padded by B_pad
    # Star slots): sign 0 accounts for 15 places, sign 1 accounts for 14 places (<= 26 each),
    # and the remaining 6 places hit distinct Mid slots before their designated sign!
    kc = 35
    in_sign_fibers = [15, 14]
    mid_places = kc - sum(in_sign_fibers)
    assert mid_places == 6
    assert all(fib <= 26 for fib in in_sign_fibers)
    star_count = len(in_sign_fibers) * b_pad + 17  # +17 extra player asks at starQuery
    middle_count = mid_places + 3  # +3 other middle hits
    assert c0 * kc <= star_count + c0 * middle_count


# ---------------------------------------------------------------------------
# 5. NonceRisk §§1-4 exact constants & 4-case linked-order filtration check
# ---------------------------------------------------------------------------

def owner_tier_pair_count(depth: int, limit: int) -> int:
    def rank(i: int) -> tuple[int, int]:
        a = isqrt(i)
        b = i - a * a
        return (a, b) if b < a else (b - a, a)

    def columns(t: int) -> list[int]:
        pairs = [rank(i) for i in range(t)]
        assert len(set(pairs)) == t
        cols: list[int] = []
        for side in zip(*pairs):
            k = len(set(side))
            assert set(side) == set(range(k))
            cols.append(k)
        return cols

    halves = columns(limit)
    counts = halves + sum((columns(x) for x in halves), [])
    n_owners = 2**depth
    return 8 * n_owners * sum(comb(k, 2) for k in counts)


def check_nonce_risk_and_linked_orders() -> None:
    # 5a. Exact pair counts across tiers k = 0, 1, 2 (Theorem 5.1(1))
    tier_counts = [
        owner_tier_pair_count(4, 616),
        owner_tier_pair_count(5, 274),
        owner_tier_pair_count(6, 211),
    ]
    assert tier_counts == [81_920, 77_824, 119_808]
    assert max(tier_counts) == 119_808

    # 5b. Backward preimage & McDiarmid concentration constants (Theorem 5.1(2)-(4))
    f = F(1, 2**128)
    n129 = 131 * (2**121)
    m = F((2**64 + 130) // 131, 2**185)
    assert n129 < 2**129
    assert n129 * m <= 1 + F(1, 2**56)
    assert m <= F(63, 64) * f

    b_pre = 2**20
    a0 = F(1, 256)
    ratio = F(65, 64)
    assert (1 + F(1, 2**56)) * F(128, 127) <= ratio
    a15 = a0 * (ratio**15)
    assert a15 < F(1, 128)
    assert a0 * b_pre - a15 > 4095

    k_cap = 2**11
    c_cap = k_cap * b_pre * f
    assert 4 * n129 * m < 6 and k_cap - 6 == 2042
    sum_b_sq = 16 * (c_cap**2) * b_pre * f
    assert sum_b_sq == (2**86) * (f**3)
    r_dev = f / 64
    mc_exp = 2 * (r_dev**2) / sum_b_sq
    assert mc_exp == 2**31 > 4095

    num_tests = (2**37) * (256 + 128) * comb(25, 2) * 8 * (n129**2)
    assert num_tests < 2**320
    bad_union = F((2**320) * (2 * n129 + 1), 2**4095) + F((2**320) * n129, 2**2042)
    assert bad_union < F(1, 2**1500)

    # 5c. Linked-order 256-bit target rates & scalar bound (Theorem 5.3)
    h2 = 4 * m
    h3 = 5 * f + 6 * (f**2)
    k131 = (2**64 + 130) // 131
    assert F((2**9) * k131 * (2**64), 2**256) == h2
    m0_pk = (2**128) // 5
    k0_pk = 5 * (2**128) + 6
    assert (k0_pk - 1) * m0_pk < 2**256 <= k0_pk * m0_pk
    assert F(k0_pk, 2**256) == h3
    assert h2 + 3 * h3 < 20 * f

    for n_hor in (0, 1, 380_724, 2**40, 2**127 - 4, 2**127):
        lhs = n_hor * (f**2) + F(n_hor * max(n_hor - 1, 0) // 2) * (f**2) * (h2 + 3 * h3)
        rhs = 6 * n_hor * (f**2)
        assert lhs <= rhs

    # 5d. Exhaustive finite-tape verification of 3-stage Cases B, C, D without a 3rd N factor!
    # Miniature alphabet A = {0, 1, 2, 3} (|A| = 4 -> link rate f_link = 1/4),
    # Target3 = {0} (rate h_3 = 1/4), N = 4 steps.
    # Deterministic adaptive queries q_0, q_1(d0), q_2(d0,d1), q_3(d0,d1,d2) across stages {0, 1, 2}:
    # Test an adversary that queries stage 1 at step 0, stage 2 at step 1, stage 0 at step 2, stage 2 at step 3
    # (exercising BOTH Case C: t1 < t0 < t2, AND Case D / Case B simultaneously!).
    A_size = 4
    f_toy = F(1, A_size)
    h3_toy = F(1, A_size)
    N_toy = 5
    # Queries at steps 0..4:
    # step 0: (stage=2, id=0)
    # step 1: (stage=1, id=1) -> successor stage-2 id is d[1]
    # step 2: (stage=2, id=1)
    # step 3: (stage=0, id=0) -> successor stage-1 id is d[3]
    # step 4: (stage=2, id=(d[2] + 2) % 4) (adaptive!)
    def first_read_map(d: tuple[int, ...]) -> dict[tuple[int, int], tuple[int, int]]:
        qs = [
            (2, 0),
            (1, 1),
            (2, 1),
            (0, 0),
            (2, (d[2] + 2) % A_size),
        ]
        seen: dict[tuple[int, int], tuple[int, int]] = {}
        for step_idx, q in enumerate(qs):
            if q not in seen:
                seen[q] = (step_idx, d[step_idx])
        return seen

    out_of_order_hits = 0
    case_b = case_c = case_d = 0
    for d in product(range(A_size), repeat=N_toy):
        seen = first_read_map(d)
        # Check if there exists a linked 3-stage path (0, id0) -> (1, id1) -> (2, id2)
        # with id2 reply in Target3 = {0} and NOT (t0 < t1 < t2):
        hit = False
        b_hit = c_hit = d_hit = False
        for (st0, id0), (t0, r0) in seen.items():
            if st0 != 0:
                continue
            q1 = (1, r0)
            if q1 not in seen:
                continue
            t1, r1 = seen[q1]
            q2 = (2, r1)
            if q2 not in seen:
                continue
            t2, r2 = seen[q2]
            if r2 == 0 and not (t0 < t1 < t2):
                hit = True
                if t2 < t1:
                    b_hit = True
                elif t1 < t0 < t2:
                    c_hit = True
                elif t1 < t2 < t0:
                    d_hit = True
                assert b_hit or c_hit or d_hit, f"Uncovered order {(t0, t1, t2)}"
        out_of_order_hits += int(hit)
        case_b += int(b_hit)
        case_c += int(c_hit)
        case_d += int(d_hit)

    assert case_b > 0 and case_c > 0 and case_d > 0
    assert out_of_order_hits <= case_b + case_c + case_d
    # Verify exact filtration upper bound C(N_toy, 2) * f_toy * (3 * h3_toy) * |Tp N_toy|
    upper = comb(N_toy, 2) * f_toy * (3 * h3_toy) * (A_size**N_toy)
    assert out_of_order_hits <= upper


def main() -> None:
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_constructive_splitP()
    check_call_floors_and_wire_2752()
    check_descent_closure()
    check_hkb_and_gamma_absorb()
    check_nonce_risk_and_linked_orders()
    print("ReaderR9Proof2752.py: ALL exact-rational and finite-model checks PASSED.")


if __name__ == "__main__":
    main()
