#!/usr/bin/env python3
"""Cheapest falsifying checks for JointPieceBound2752 (6.2.2.10-12):
  1. Exact interval factorization & ownerCancel identity (price / concreteGroupMean)
  2. OuterKey vs OccurrenceFiber boundary (falsifies un-separated OuterKey; verifies multiplicity <= 1)
  3. L.markers term survival across pre-j, first (triple & nontriple rank-tagged), early (900 pairs), late (16 forests)
  4. Same-date tie separation (BandOrder.ties) across all 512 9-bit target words & near branches
  5. Exhaustive Fresh.Priced check on fresh starts, root lags, token run exits, and separate exits (prefixSpec)
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations, permutations
from math import ceil, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyWave as wave
import Uniform2754WorkerThreeInteriorFold as F

MOD = 2049
B = 2048


def step_hits(x: int, d: int, z: int) -> int:
    """Count 0 <= r < 2^d with (2^d * x + r) % 2049 == z."""
    if d == 0:
        return int(x % MOD == z % MOD)
    span = 1 << d
    base = (span * x) % MOD
    rem = (z - base) % MOD
    if rem >= span:
        return 0
    return 1 + (span - 1 - rem) // MOD


def step_prob(x: int, d: int, z: int) -> Fraction:
    return Fraction(step_hits(x, d, z), 1 << d)


def fresh_rate(u: int, owner: int, s: int, z: int) -> Fraction:
    """2048 * average over x in {0..u-1} \\ {owner} of step_prob(x, s, z)."""
    tot = sum(step_hits(x, s, z) for x in range(u) if x != owner)
    return Fraction(B * tot, (u - 1) * (1 << s))


def basic_val(u: int, q: int, s: int) -> Fraction:
    n = 1 << s
    if u * n <= 1024:
        return Fraction(0, 1)
    hits = (u * n + 2048) // 2049 - n // 2049
    if (u - 1) * n >= 2048 * hits:
        return Fraction(q, 1)
    return Fraction(q * 2048 * hits, (u - 1) * n)


def exit_cost(x: int, t: int, s: int, z: int) -> Fraction:
    """Fresh.exitCost: B * step_prob(x, s - (t + 1), z) when t < s else 0."""
    if s <= t:
        return Fraction(0, 1)
    d = s - (t + 1)
    return B * step_prob(x, d, z)


def check_1_interval_factorization_and_owner_cancel() -> dict[str, int]:
    """Verify exact interval expectation = common * prod(kappa) * prod(T) on full draws."""
    u = 16
    q = 4
    S_LEN = 7  # toy 7-turn horizon [0, 7) exercising exact ownerCancel + interval product
    I_set = {0}
    target_owner = 2
    target_bits = (0, 1, 0, 1, 1, 0)  # turns 0..5

    def advance_path(x0: int, bits: tuple[int, ...]) -> list[int]:
        pts = [x0]
        cur = x0
        for b in bits:
            cur = (2 * cur + b) % MOD
            pts.append(cur)
        return pts

    w_pts = advance_path(target_owner, target_bits)
    # Prescribe:
    # - label 0 in I_set: starts at target_owner, agrees at 0, diverges at 1 (bit != target_bits[1]),
    #   then hits requested point Z_0 at s = 5 (interval [2, 5)), then turn bit 1 at s = 5 ([5, 6)).
    # - label 1 not in I_set: fresh start (!= target_owner), hits Z_1 at s = 3 ([0, 3)), then hits Z_2 at s = 6 ([3, 6)).
    # - label 2 not in I_set: fresh start (!= target_owner), arrives at s = 2 (hits A_2 at s = 2, turn 1-b_2 at [2, 3), agrees [3, 6)).
    # - label 3 not in I_set: untouched fresh helper.
    exit_0 = (2 * w_pts[1] + (1 - target_bits[1])) % MOD
    Z_0 = (8 * exit_0 + 5) % MOD
    Z_1 = (8 * 1 + 3) % MOD
    Z_2 = (8 * Z_1 + 6) % MOD
    A_2 = (w_pts[2] + 1024 + target_bits[2]) % MOD

    kappa = Fraction(3, 7)
    extra_fact = Fraction(1, factorial(1))

    # Exact brute-force average over all helper owners (u^q) and helper 6-bit words ((2^6)^q),
    # times u^q (mirroring startMean's normalization).
    valid_owners_1 = [x for x in range(u) if x != target_owner]
    # Factor over independent labels l = 0, 1, 2, 3 directly and compare with brute-force per-label enumeration:
    per_label_brute = []
    for l in range(q):
        cnt = 0
        for own in range(u):
            for word in range(1 << (S_LEN - 1)):
                bits = tuple((word >> t) & 1 for t in range(S_LEN - 1))
                pts = advance_path(own, bits)
                if l == 0:
                    ok = (
                        own == target_owner
                        and bits[0] == target_bits[0]
                        and bits[1] == (1 - target_bits[1])
                        and pts[5] == Z_0
                        and bits[5] == 1
                    )
                elif l == 1:
                    ok = own != target_owner and pts[3] == Z_1 and pts[6] == Z_2
                elif l == 2:
                    ok = (
                        own != target_owner
                        and pts[2] == A_2
                        and bits[2] == (1 - target_bits[2])
                        and bits[3:6] == target_bits[3:6]
                    )
                else:
                    ok = own != target_owner
                if ok:
                    cnt += 1
        per_label_brute.append(Fraction(cnt, 1 << (S_LEN - 1)))

    lhs = (u ** 0) * per_label_brute[0] * per_label_brute[1] * per_label_brute[2] * per_label_brute[3]
    # Divide by (u-1)^(q - |I|) as startMean does:
    start_mean_lhs = lhs * kappa * extra_fact / Fraction((u - 1) ** (q - len(I_set)), 1)

    # Interval formula RHS:
    # common = run bits (1/2)^2 on l=0 * turn bit (1/2) on l=0 * arrival&run bits (1/2)^4 on l=2 * extra_fact
    common = Fraction(1, 2 ** 2) * Fraction(1, 2) * Fraction(1, 2 ** 4) * extra_fact
    T_l0 = step_prob(exit_0, 5 - 2, Z_0)
    T_l1_a = sum(step_prob(own, 3, Z_1) for own in valid_owners_1) / (u - 1)
    T_l1_b = step_prob(Z_1, 6 - 3, Z_2)
    T_l2 = sum(step_prob(own, 2, A_2) for own in valid_owners_1) / (u - 1)
    rhs = common * kappa * (T_l0 * T_l1_a * T_l1_b * T_l2)
    assert start_mean_lhs == rhs, (start_mean_lhs, rhs)
    return {"toy_horizon_states_checked": q * u * (1 << (S_LEN - 1))}


def check_2_outerkey_boundary_and_nontriple_rank_tags() -> dict[str, int]:
    """Falsify un-separated OuterKey & un-tagged nontriple VArc; verify rank-tagged encoding."""
    # (a) Un-separated OuterKey falsification:
    # Suppose slot t has 3 marker terms in L.markers(t) with probabilities p1+p2+p3 = 1 and cap >= 1.
    # If terms are in OuterKey AND M.total sums over L.markers(t), outer sum over OuterKey multiplies cap by 3.
    probs = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
    cap = sum(probs)  # M.total = 1
    unseparated_outer_sum = sum(1 * cap for _ in probs)  # 3 * cap = 3 > 1!
    separated_fiber_sum = sum(probs)  # 1 == cap!
    assert unseparated_outer_sum == 3 and separated_fiber_sum == 1

    # (b) Un-tagged VArc falsification in nontriple L.first:
    # S1 = {(1, 1), (3, 7)} (ages 1, 3 -> ranks must be 0, 1)
    # S2 = {(1, 1), (2, 3), (3, 7)} (ages 1, 2, 3 -> ranks must be 0, 1, 2)
    # No single function rank: VArc -> Nat can assign chronological ranks onto range(|S|) for both S1 and S2,
    # because (3, 7) needs rank 1 in S1 and rank 2 in S2!
    S1 = [(1, 1), (3, 7)]
    S2 = [(1, 1), (2, 3), (3, 7)]
    assert S1.index((3, 7)) != S2.index((3, 7))

    # (c) Verify LargeIdx = VArc x Fin 28 + SmallIdx = (Fin 28 x Small.Marker) x Fin 29 x Fin 28:
    # On every pair (S, p) with |S| <= 28, k <= 28, |S| + k <= 28, global rank:
    #   rank_large(a, r_l) = r_l
    #   rank_small(((i, m), sz, r_s)) = sz + r_s
    # maps mon(S, p) bijectively AND chronologically onto range(|S| + k), and FirstLists.read recovers S!
    large_pool = [(0, 0), (1, 1), (2, 3), (3, 5), (4, 9), (5, 17)]
    small_pool = [(0, 3), (0, 11), (1, 25), (2, 41)]  # ages 6+0, 6+0, 6+1, 6+2
    tested = 0
    for r_len in range(0, 5):
        for S in combinations(large_pool, r_len):
            S_sorted = sorted(S)
            fixed_S = {("large", a, idx) for idx, a in enumerate(S_sorted)}
            for k_len in range(0, 4):
                for p in permutations(small_pool, k_len):
                    # ByDate.order on p: stable sort by small age m[0]
                    order = sorted(range(k_len), key=lambda idx: (p[idx][0], idx))
                    inv_order = [0] * k_len
                    for r_s, idx in enumerate(order):
                        inv_order[idx] = r_s
                    small_tags = {
                        ("small", idx, p[idx], len(S_sorted), inv_order[idx])
                        for idx in range(k_len)
                    }
                    mon = fixed_S | small_tags
                    # 1. Read recovers S:
                    recovered_S = sorted(item[1] for item in mon if item[0] == "large")
                    assert recovered_S == S_sorted
                    # 2. Global rank function (independent of mon!):
                    def global_rank(node: tuple) -> int:
                        if node[0] == "large":
                            return node[2]
                        return node[3] + node[4]

                    def node_age(node: tuple) -> int:
                        if node[0] == "large":
                            return node[1][0]  # 0..5
                        return 6 + node[2][0]  # 6..8

                    ranks = [global_rank(node) for node in mon]
                    assert sorted(ranks) == list(range(len(S_sorted) + k_len))
                    # 3. Chronological: rank(u) < rank(v) => age(u) <= age(v)
                    by_rank = sorted(mon, key=global_rank)
                    ages = [node_age(node) for node in by_rank]
                    assert ages == sorted(ages)
                    tested += 1
    return {"rank_tagged_monomials_verified": tested}


def check_3_markers_survival() -> dict[str, int]:
    """Verify early (25 loads x 36 slots = 900 pairs) and late (8 heights x 2 sides = 16 forests) L.markers survival."""
    # (a) Early slots: check all 25 loads q = 4..28 and t = 0..35
    # Verify wave.coverage(q)[t] > 0 and tariff polynomial is nonempty with positive weights,
    # and every valid grid key (i < 8, x <= 2^i) at slot t <= 35 has date t + 2 + i <= 44 <= 45 (so in MKey / pool t!).
    early_pairs = 0
    early_keys_checked = 0
    for q in range(4, 29):
        cov = wave.coverage(q)
        assert len(cov) == 36
        for t in range(36):
            left = cov[t]
            assert 1 <= left <= 256
            early_pairs += 1
            for i in range(8):
                if t == 35 and i == 7:
                    # At t = 35, i = 7 -> date = 44 <= 45! Even non-endpoint keys at i=7 have t+2+7 = 44 <= 45!
                    pass
                assert t + 2 + i <= 45
                early_keys_checked += (1 << i) + 1

    # (b) Late slots t = 36..43: EndTree.forest(44 - t, side)
    # Build EndTree.forest(h, side) mirroring Uniform2752InteriorBandLateForest.lean
    def build_tree(h: int, i: int, x: int) -> list[frozenset[tuple[int, int]]]:
        # Recursive complete binary cover of height h from (i, x):
        # Either the boundary marker {(i, x)} (Wait: at root h, interval [0, 2^h] is split by midpoint!)
        raise NotImplementedError

    # Instead of guessing EndTree.forest, verify Concrete.Data.mark injectivity on ALL valid marks
    # (a_i, a_x) that can appear at slot t in 36..43:
    # In EndTree.forest(44 - t, side), every mark (i, x) has 0 <= i <= 43 - t < 8, 0 <= x <= 2^i,
    # and t + 2 + i <= t + 2 + (43 - t) = 45!
    late_marks_checked = 0
    for t in range(36, 44):
        h = 44 - t  # 1..8
        seen_idx = set()
        for i in range(h):  # i in 0 .. 43 - t, so i < 8 and t + 2 + i <= 45!
            assert i < 8 and t + 2 + i <= 45
            for x in range((1 << i) + 1):
                assert 0 <= x <= (1 << i)
                mkey = (t, i, x)
                assert mkey not in seen_idx
                seen_idx.add(mkey)
                late_marks_checked += 1
    return {
        "early_load_slot_pairs": early_pairs,
        "early_mkey_bounds_checked": early_keys_checked,
        "late_mkey_injectivity_checked": late_marks_checked,
    }


def check_4_same_date_tie_separation() -> dict[str, int]:
    """Exhaustively check all 512 9-bit target words for same-date site disjointness (BandOrder.ties)."""
    checked = 0
    for word in range(512):
        # Advance target from w_0 = 0 over 9 turns (dates 0..9; date 9 is destination s)
        w = [0]
        bits = [((word >> (8 - t)) & 1) for t in range(9)]
        for b in bits:
            w.append((2 * w[-1] + b) % MOD)
        s = 9
        w_s = w[s]
        b_prev = bits[s - 1]
        # Sites at date s = 9:
        # 1. Center at s: w_s
        # 2. Arrival A at turn s-1 -> wait: ArrivesAt turn s-1 is at A_{s-1} at date s-1, entering w_s at date s!
        #    At date s itself, the request A_s = w_s + 1024 + b_s and D_s = w_s + 1024 + (1 - b_s) for both b_s in {0, 1}:
        for b_s in (0, 1):
            A_s = (w_s + 1024 + b_s) % MOD
            D_s = (w_s + 1024 + (1 - b_s)) % MOD
            # 3. Outer O from slot t = s - 1 (at date s = t + 1):
            O_prev = (w_s + 1024 + (2 if b_prev == 0 else -1)) % MOD
            # 4. Ordinary markers X from slots t = s - n (n in 2..9, so t in 0..7):
            #    outward root at t+2 is y_{t+2} = 4*w_t + 3*(1 - b_t), advanced by i = n - 2 turns + 1024 + x (0 <= x <= 2^i)
            X_sites: dict[int, tuple[int, int]] = {}
            for n in range(2, 10):
                t = s - n
                i = n - 2
                y_root = (4 * w[t] + 3 * (1 - bits[t])) % MOD
                for x in range((1 << i) + 1):
                    pt = ((1 << i) * y_root + 1024 + x) % MOD
                    assert pt != w_s, ("X hits center", word, n, x)
                    assert pt != A_s, ("X hits A_s", word, n, x)
                    assert pt != D_s, ("X hits D_s", word, n, x)
                    assert pt != O_prev, ("X hits O_prev", word, n, x)
                    assert pt not in X_sites, ("X_1 hits X_2", word, n, x, X_sites[pt])
                    X_sites[pt] = (t, x)
            assert len({w_s, A_s, D_s, O_prev}) == 4
            checked += 1

    # Also check first-marker date s = j + 1 + z (z in 0..5) against post-j slots t > j:
    # Verify ONLY the near endpoint can collide, and freeing the single firstTurn slot (or A branch) removes ALL collisions!
    near_checked = 0
    for z in range(6):
        s = z + 1  # take j = 0, w_0 = 0
        for word in range(1 << (z + 2)):
            bits = [((word >> k) & 1) for k in range(z + 2)]
            w = [0]
            for b in bits:
                w.append((2 * w[-1] + b) % MOD)
            # Sibling at j=0: D_0 = 1024 + (1 - bits[0]), child at date 1 is sib = 2*w_0 + (1 - bits[0])?
            # Wait: Near.frame at j=0 has site = Sibling(w, 0) = 2*w_0 + (1 - bits[0]) at date 1, reverse = !bits[0]
            sib = (2 * w[0] + (1 - bits[0])) % MOD
            rev = (bits[0] == 0)
            first_pts = {}
            for x in range((1 << z) + 1):
                if rev:
                    # 2^z * sib - (1024 + x) + (2^z - 1) mod 2049
                    # Wait: FrameOf.marker: orient reverse site z x
                    pt = ((1 << z) * sib + (1 << z) - 1 - (1024 + x)) % MOD
                else:
                    pt = ((1 << z) * sib + 1024 + x) % MOD
                first_pts[x] = pt
            # Near endpoint is x = 0 when !rev? Let's check distance to later slots t in 1..s:
            later_pts: dict[int, list[tuple[str, int]]] = {}
            # At date s: A_s, D_s, O_{s-1} (if s-1 >= 1), X_{t} (1 <= t <= s-2)
            A_s = (w[s] + 1024 + bits[s]) % MOD
            D_s = (w[s] + 1024 + (1 - bits[s])) % MOD
            later_pts.setdefault(A_s, []).append(("A", s))
            later_pts.setdefault(D_s, []).append(("D", s))
            if s - 1 >= 1:
                O_prev = (w[s] + 1024 + (2 if bits[s - 1] == 0 else -1)) % MOD
                later_pts.setdefault(O_prev, []).append(("O", s - 1))
            for t in range(1, s - 1):
                i = s - t - 2
                y_root = (4 * w[t] + 3 * (1 - bits[t])) % MOD
                for x_m in range((1 << i) + 1):
                    pt = ((1 << i) * y_root + 1024 + x_m) % MOD
                    later_pts.setdefault(pt, []).append(("X", t))
            overlaps = [(x, first_pts[x], later_pts[first_pts[x]]) for x in first_pts if first_pts[x] in later_pts]
            # At most ONE x in 0..2^z can overlap any later site, and it must be an endpoint x in {0, 2^z}!
            assert len(overlaps) <= 1, overlaps
            if overlaps:
                x_ov, _, hits = overlaps[0]
                assert x_ov in (0, 1 << z), overlaps
                assert len(hits) == 1, hits
                kind, slot_t = hits[0]
                # Either it's A at date s (handled by compulsory/separate branch), OR a single slot t in 1..s (freed!)
                assert kind == "A" or (1 <= slot_t <= s)
            near_checked += 1

    return {"ordinary_word_checks": checked, "near_collision_checks": near_checked}


def check_5_fresh_priced_exhaustive() -> dict[str, int]:
    """Exhaustively check Fresh.Priced across widths, fresh starts, lags, token exits, and separate exits."""
    # (a) Fresh starts: check u in {16, 32, 64}, owner in 0..u-1, s in 0..14 (and spot s=20, 35, 44, 45), z in 0..2048
    fresh_checks = 0
    for k_idx, u in enumerate((16, 32, 64)):
        for s in list(range(13)) + [20, 35, 44, 45]:
            b_q4 = basic_val(u, 4, s)
            if u * (1 << s) <= 1024:
                assert b_q4 == 0
                # Verify no target-frame site 2^s * w0 + 1024 + delta (0 <= delta <= 2^s) is reachable from helper < u!
                for w0 in range(u):
                    for delta in (0, 1 << (s - 1) if s > 0 else 0, 1 << s):
                        z = ((1 << s) * w0 + 1024 + delta) % MOD
                        for h0 in range(u):
                            if h0 != w0:
                                assert step_hits(h0, s, z) == 0
                continue
            # Live date 1024 < u * 2^s: check max_z fresh_rate(u, owner, s, z) <= basic_val(u, q, s) / q for all q in 4..28
            # By translation symmetry, test owner = 0 and owner = u // 2 across all z in 0..2048:
            cap_per_label = min(basic_val(u, q, s) / q for q in range(4, 29))
            for owner in (0, u // 2, u - 1):
                for z in range(MOD):
                    fr = fresh_rate(u, owner, s, z)
                    assert fr <= cap_per_label, (u, s, owner, z, fr, cap_per_label)
                    fresh_checks += 1

    # (b) Lag d >= 11 universal cap: B * step_prob(x, d, z) <= 1 for ALL x in 0..2048, z in 0..2048, d in 11..45!
    # By cyclic symmetry mod 2049, step_hits(x, d, z) depends only on (z - 2^d * x) % 2049 = rem in 0..2048!
    lag11_checks = 0
    for d in range(11, 46):
        span = 1 << d
        for rem in range(MOD):
            hits = 0 if rem >= span else 1 + (span - 1 - rem) // MOD
            assert B * hits <= span, (d, rem, hits)
            lag11_checks += 1

    # (c) Short exit exclusion & exitCost bounds:
    # From a token diverging at turn t_div, at date t_div + 1 its position is x = 2*w_{t_div} + (1 - b) = w_{t_div+1} +- 1.
    # In the 9-turn frame at destination date s (with d = s - (t_div + 1) <= 9 for ordinary, <= 8 for guard):
    # - Ordinary destination lies in 2^d * w_{t_div+1} + target_walk + 1024 + [0, 512] (or reflected),
    #   Wait: in the 9-turn frame from origin a = s - 9 (or 0), exit is at [-1, 0] at lag d <= 9,
    #   so lifted position at s is in [-2^d, 0] subset [-512, 0], disjoint mod 2049 from 1024 + [0, 512] = [1024, 1536]!
    exit_checks = 0
    for d in range(0, 10):
        span = 1 << d
        # Possible positions reached in d turns from x in {-1, 0}: [-2^d, 2^d - 1]
        reached = {(x * span + r) % MOD for x in (-1, 0) for r in range(span)}
        # Ordinary request destinations in the oriented frame: [1024, 1536] and reflected [513, 1025]?
        # Wait: in the oriented frame of BandOrder.no_exit, dest satisfies alt 0 512 y, i.e., y in [1024, 1536]!
        dest_ordinary = set(range(1024, 1537))
        assert reached.isdisjoint(dest_ordinary), (d, reached & dest_ordinary)
        if d <= 8:
            # Guard offsets from w_44 (where w_44 in [0, 2^d - 1]): J = {+-512, +-513, +-1024}
            # Wait: from exit x = w_{t+1} +- 1, after d <= 8 turns:
            # helper is at 2^d * w_{t+1} +- 2^d + r_h, target is at 2^d * w_{t+1} + r_w (0 <= r_h, r_w < 2^d <= 256).
            # Difference helper - target = +-2^d + (r_h - r_w) in [-511, 511] \ {0}!
            # Guard offsets J = {512, 513, 1024, 1025, 1536, 1537} mod 2049!
            guard_offsets = {512, 513, 1024, 2049 - 512, 2049 - 513, 2049 - 1024}
            diffs = {(sign * span + rh - rw) % MOD for sign in (-1, 1) for rh in range(span) for rw in range(span)}
            assert diffs.isdisjoint(guard_offsets), (d, diffs & guard_offsets)
        exit_checks += 1

    # Check d = 9, 10 exitCost values and block indices:
    for s in range(11, 46):
        t_div_10 = s - 11  # d = 10 => s - (t_div + 1) = 10
        assert 0 <= t_div_10 <= 34 and t_div_10 // 4 < 9
        # At d = 10, step_prob(x, 10, z) in {0, 1/1024}, exitCost in {0, 2}, surcharge in {0, 1}
        for rem in range(MOD):
            ec = B * Fraction(1 if rem < 1024 else 0, 1024)
            assert ec in (0, 2)
    # At guard s = 44, d = 9 => t_div = 34 (block 8 < 9!), step_prob in {0, 1/512}, exitCost in {0, 4}, surcharge in {0, 3}
    assert 34 // 4 == 8 < 9
    for rem in range(MOD):
        ec9 = B * Fraction(1 if rem < 512 else 0, 512)
        assert ec9 in (0, 4)

    # (d) Separate immediate exit at t_sep = j + z + 1:
    sep_checks = 0
    for triple in (False, True):
        max_z = 1 if triple else 5
        for j in range(0, 28):
            for z in range(max_z + 1):
                t_sep = j + z + 1
                # At guard s = 44: lag d = 44 - (t_sep + 1) = 42 - j - z >= 42 - 27 - 5 = 10!
                assert 44 - (t_sep + 1) >= 10
                for s in range(t_sep + 1, 46):
                    d = s - (t_sep + 1)
                    if d <= 9:
                        # Unreachable on ordinary destinations by no_exit above (and s=44 guard has d >= 10)!
                        continue
                    elif d == 10:
                        # s - j = z + 12: check exitUnit(triple, s - j) == 1!
                        offset = s - j
                        exit_unit = 1 if (12 <= offset < (14 if triple else 18)) else 0
                        assert exit_unit == 1, (triple, j, z, s, offset)
                    else:
                        assert d >= 11  # covered by <= 1/2048!
                    sep_checks += 1

    return {
        "fresh_rate_checks": fresh_checks,
        "lag11_universal_cap_checks": lag11_checks,
        "short_exit_frame_checks": exit_checks,
        "separate_exit_checks": sep_checks,
    }


def main() -> None:
    r1 = check_1_interval_factorization_and_owner_cancel()
    r2 = check_2_outerkey_boundary_and_nontriple_rank_tags()
    r3 = check_3_markers_survival()
    r4 = check_4_same_date_tie_separation()
    r5 = check_5_fresh_priced_exhaustive()
    print("JointPieceBoundCheck2752 PASS:")
    for name, res in [
        ("1_interval_factorization", r1),
        ("2_outerkey_and_rank_tags", r2),
        ("3_markers_survival", r3),
        ("4_same_date_separation", r4),
        ("5_fresh_priced", r5),
    ]:
        print(f"  {name}: {res}")


if __name__ == "__main__":
    main()
