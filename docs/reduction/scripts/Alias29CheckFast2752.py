"""Exact algebraic verification and operation/byte census for Alias29CheckFast2752 across loads q = 7..28."""
from math import comb
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]

R_BITS = 720
R_VAL = 1 << R_BITS
S_VAL = 1 << 192
R_MOD = S_VAL * S_VAL  # R_flat = S^2 = 2^384


def shape_j(j):
    return j if j < 2 else (2 if j < 8 else 8)


def start_uj(u, j):
    if j == 0:
        return 4
    if j == 1:
        return 3 if u == 16 else (2 if u == 32 else 1)
    return 0


def num_ub(u, b):
    if b == 0:
        return 0
    if b <= 2:
        return u
    if b == 3:
        return 2 * u - 1
    if b == 4:
        return 32 * u - 31
    return 1


def den_ub(u, b):
    if b <= 2:
        return 4096 * (u - 1)
    if b == 3:
        return 8192 * (u - 1)
    if b == 4:
        return 131072 * (u - 1)
    return 4096


def blocked_sac(s, a, c):
    return (s >= 2 and a > 0) or (s == 4 and c > 0)


def step7(wt, coeffs):
    """Multiply degree-<=6 polynomial coeffs by (1 + wt * U) mod U^7."""
    return tuple(
        coeffs[m] + (wt * coeffs[m - 1] if m > 0 else 0)
        for m in range(7)
    )


def pow_step7(wt, exp, init=(1, 0, 0, 0, 0, 0, 0)):
    cur = init
    for _ in range(exp):
        cur = step7(wt, cur)
    return cur


def poly_deg6_coef(n, y, z, ty, tz, p, d_val):
    """Compute all (a, c) with a + c <= 6 via two 7-entry scalar lists (zero 584k-bit bignums)."""
    y_sub = max(0, y - ty)
    z_sub = max(0, z - tz)
    d1 = d_val // 2048
    d2 = d_val // 1024
    alpha = pow_step7(d1, z_sub)
    alpha = pow_step7(d2, tz, alpha)
    alpha = pow_step7(p, n, alpha)
    beta = pow_step7(d1, y_sub)
    beta = pow_step7(d2, ty, beta)
    out = {}
    max_scalar = max(max(alpha), max(beta))
    for c in range(7):
        for a in range(7 - c):
            tot = 0
            for r in range(c + 1):
                m = a + c - r
                tot += beta[r] * alpha[m] * comb(m, a)
            out[a, c] = tot
    return out, max_scalar


def suggest_keys(q, j):
    """Exact mirror of Alias29Host.Suggest.keys q j."""
    lim = min(10, q)
    out = []
    for tz in range(2 if j == 11 else 1):
        for ty in range(2 if j >= 10 else 1):
            for tx in range(2 if (j == 9 or j == 10) else 1):
                for z in range(tz, (lim + 1) if j >= 3 else 1):
                    for y in range(ty, (lim + 1 - z) if j >= 2 else 1):
                        for x in range(tx, (lim + 1 - z - y) if j >= 1 else 1):
                            for k in range(lim + 1 - z - y - x):
                                out.append((k, x, y, z, tx, ty, tz))
    return out


def verify_algebraic_identities():
    """Verify trinomial choose, degree-6 univariate poly, and (z,tz)-free group record."""
    # 1. Verify trinomial identity for N = 0..28 on 584,641-bit pair(1)^N at extremal N in {0, 1, 7, 14, 28}.
    pair1 = 1 + R_VAL + (R_VAL << (R_BITS * 28))  # 1 + R + R^29
    for n_exp in (0, 1, 7, 14, 28):
        big = pair1 ** n_exp
        for c in range(n_exp + 1):
            for a in range(n_exp + 1 - c):
                got = (big >> (R_BITS * (a + 29 * c))) & (R_VAL - 1)
                exp = comb(n_exp, a + c) * comb(a + c, a)
                assert got == exp, (n_exp, a, c, got, exp)

    # 2. Verify degree-6 univariate poly_deg6_coef against full 584k-bit poly on representative cases
    #    including off-domain natural subtraction (ty > y, tz > z) and max load q = 28.
    test_cases = [
        (28, 0, 0, 0, 0, 1, 4096),
        (18, 5, 5, 1, 1, 16, 4096 * 15),
        (15, 4, 6, 1, 0, 63, 8192 * 31),
        (12, 0, 0, 1, 1, 993, 131072 * 31),  # off-domain ty=1>y=0, tz=1>z=0!
        (0, 5, 5, 1, 1, 64, 4096 * 63),
    ]
    max_ab_bits = 0
    for n, y, z, ty, tz, p, d_val in test_cases:
        y_sub = max(0, y - ty)
        z_sub = max(0, z - tz)
        r29 = 1 << (R_BITS * 29)
        pair_d1 = 1 + (d_val // 2048) * (R_VAL + r29)
        pair_d2 = 1 + (d_val // 1024) * (R_VAL + r29)
        pair_p = 1 + p * (R_VAL + r29)
        big_v = (
            ((1 + (d_val // 2048) * r29) ** y_sub)
            * ((1 + (d_val // 1024) * r29) ** ty)
            * (pair_d1 ** z_sub)
            * (pair_d2 ** tz)
            * (pair_p ** n)
        )
        fast_map, max_sc = poly_deg6_coef(n, y, z, ty, tz, p, d_val)
        max_ab_bits = max(max_ab_bits, max_sc.bit_length())
        for c in range(7):
            for a in range(7 - c):
                got = (big_v >> (R_BITS * (a + 29 * c))) & (R_VAL - 1)
                assert got == fast_map[a, c], (n, y, z, ty, tz, a, c)

    # 3. Verify exact (z, tz)-free 7-field record reconstruction (D, Z, H, O, L, J, V) for groupDebt
    #    across all t <= 10 and multiple incoming multipliers m (odd, even, > S).
    msk_11 = sum((S_VAL - 1) * (R_MOD ** i) for i in range(11))
    d_list = [(10**55 + 7919 * i * i) for i in range(11)]
    z_list = [1234567 * (i + 1) for i in range(11)]
    h_list = [9876543 * i + (i % 3) for i in range(11)]
    l_list = [(1 << 400) * (i + 1) for i in range(11)]
    j_list = [(1 << 395) * (i % 2 + 1) for i in range(11)]

    d_sum = sum(d_list)
    z_sum = sum(z_list)
    h_sum = sum(h_list)
    o_cnt = sum(h % 2 for h in h_list)
    l_sum = sum(l_list)
    j_sum = sum(j_list)
    v_pack = sum(((S_VAL - (d_i % S_VAL)) % S_VAL) * (R_MOD ** i) for i, d_i in enumerate(d_list))

    for m_mul in (1, 2, 3, (1 << 191) + 7, (1 << 220) + 12345, (1 << 220) + 12346):
        exp_flat = sum((m_mul * d_i + S_VAL - 1) // S_VAL for d_i in d_list)
        exp_zero = sum(m_mul * z_i + (m_mul * h_i + 1) // 2 for z_i, h_i in zip(z_list, h_list))
        exp_many = sum(m_mul * l_i + ((m_mul + 1) // 2) * j_i for l_i, j_i in zip(l_list, j_list))

        e_corr = (((m_mul % S_VAL) * v_pack) & msk_11) % (R_MOD - 1)
        got_flat = (m_mul * d_sum + e_corr) // S_VAL
        got_zero = m_mul * z_sum + (m_mul * h_sum + (m_mul % 2) * o_cnt) // 2
        got_many = m_mul * l_sum + ((m_mul + 1) // 2) * j_sum
        assert (got_flat, got_zero, got_many) == (exp_flat, exp_zero, exp_many), m_mul

    return max_ab_bits


def main():
    max_ab_bits = verify_algebraic_identities()
    src = ROOT / "src"

    ac_files = sorted(src.glob("Alias29Check*.lean"))
    bf_files = [
        p for p in ac_files
        if re.fullmatch(r"Alias29Check(0[7-9]|[12]\d)[B-F]", p.stem)
    ]
    bf_bytes = sum(p.stat().st_size for p in bf_files)
    q_decide_count = sum(
        len(re.findall(r"theorem q\d+[LR]+ :", p.read_text()))
        for p in bf_files
    )

    # Exact operation counts across all 22 loads q = 7..28, stages d = 0..9 (j = 10..1).
    base_584k_pows = 0
    base_rare_calls = 0
    post_rare_calls = 0

    base_stage0_terminal_calls = 0
    post_stage0_terminal_keys = 0
    check28b_584k_pows = 0
    check28b_terminal_calls = 0

    base_edge_calls = 0
    base_nonscalar_edges = 0
    post_prefix_edges = 0
    post_prefix_nonscalar = 0
    post_stage_item_unpacks = 0

    for q in range(7, 29):
        # Broad uniform trees z1..z10 (d = 0..9, j = 10..1):
        for d in range(10):
            j = 10 - d
            s = start_uj(16, j)
            c_lim = 1 if s == 4 else (q + 1)
            for k in range(q + 1):
                c_hi = 1 if s == 4 else (q - k + 1)
                for c in range(c_hi):
                    a_hi = 1 if s >= 2 else (q - k - c + 1)
                    for a in range(a_hi):
                        if not blocked_sac(s, a, c):
                            base_584k_pows += 1
                            if q == 28 and d == 0:
                                check28b_584k_pows += 1

        # Phase trees t1..t10 (d = 0..9, j = 10..1):
        for d in range(10):
            j = 10 - d
            u = 16
            s = start_uj(u, j)
            d_val = den_ub(u, j)
            p_num = num_ub(u, j)
            ks = suggest_keys(q, j)

            # Stage-wide distinct k in rare:
            post_rare_calls += min(10, q) + 1

            # Stage-wide nonscalar (k, a, c, i) items (k >= 1, k+a+c <= 6, 1 <= i <= k+a+c):
            for k in range(1, min(6, q) + 1):
                for c in range(1 if s == 4 else (7 - k)):
                    for a in range(1 if s >= 2 else (7 - k - c)):
                        if not blocked_sac(s, a, c):
                            post_stage_item_unpacks += k + a + c

            seen_prefixes = set()
            seen_stage0_terminals = set()

            for k, x, y, z, tx, ty, tz in ks:
                n = q - k - x - y - z
                # 1 poly call (5 584k-bit powers) + 1 rare call per leaf:
                base_584k_pows += 5
                if q == 28 and d == 0:
                    check28b_584k_pows += 5
                base_rare_calls += 1
                if q - k >= 7:
                    c_hi_r = 1 if s == 4 else (q - k + 1)
                    for cr in range(c_hi_r):
                        a_hi_r = 1 if s >= 2 else (q - k - cr + 1)
                        for ar in range(a_hi_r):
                            if ar + cr >= 7 and not blocked_sac(s, ar, cr):
                                base_584k_pows += 1
                                if q == 28 and d == 0:
                                    check28b_584k_pows += 1

                poly_map, _ = poly_deg6_coef(n, y, z, ty, tz, p_num, d_val)
                c_bound = 1 if s == 4 else (min(6, q - k - x) + 1)
                for c in range(c_bound):
                    a_bound = 1 if s >= 2 else (min(6 - c, min(n + z, q - k - x - c)) + 1)
                    for a in range(a_bound):
                        if poly_map[a, c] == 0 or blocked_sac(s, a, c):
                            continue
                        t = k + a + c
                        rem = min(y, q - t - x)
                        tz_in = min(ty, rem)
                        if t + x + rem >= 11:
                            continue
                        # Non-tail group: t + 1 edge calls!
                        n_edges = t + 1
                        nonsc = t if (t < 7 and k > 0) else 0
                        base_edge_calls += n_edges
                        base_nonscalar_edges += nonsc
                        if d == 0:
                            # At d = 0 (j = 10 >= 8), scalar edges call F(0) once; nonscalar call F(0) and possibly F(1) (C!=0).
                            # Lower-bound exact F(0) + F(1) calls on d=0 (j=10 => if j<10 is false, so other = f 0 too!):
                            # Notice at j = 10, `if j < 10 then 1 else 0` evaluates to 0, so `other = f 0` (2 calls to F 0 in Lean since `other := f 0` is separate from `w := f 0`!)
                            t_calls = (n_edges - nonsc) + 2 * nonsc
                            base_stage0_terminal_calls += t_calls
                            if q == 28:
                                check28b_terminal_calls += t_calls
                            for i in range(t + 1):
                                l_arg = q - i - (t - i) - x - rem
                                seen_stage0_terminals.add((i, l_arg, rem, tz_in))

                        pref_key = (k, x, y, tx, ty, a, c)
                        if pref_key not in seen_prefixes:
                            seen_prefixes.add(pref_key)
                            post_prefix_edges += n_edges
                            post_prefix_nonscalar += nonsc

            if d == 0:
                post_stage0_terminal_keys += len(seen_stage0_terminals)

    lines = [
        f"closure_inventory: total_files={len(ac_files)} total_bytes={sum(p.stat().st_size for p in ac_files)} bf_files={len(bf_files)} bf_bytes={bf_bytes} subtree_q_theorems={q_decide_count}",
        f"c3a_zero_bignum_poly_and_rare: pow584k_calls={base_584k_pows}->0 check28b_pow584k={check28b_584k_pows}->0 max_deg6_scalar_bits={max_ab_bits} rare_calls={base_rare_calls}->{post_rare_calls}",
        f"c3b_stage0_terminal_memo: stage0_terminal_calls={base_stage0_terminal_calls}->{post_stage0_terminal_keys} check28b_terminal_calls={check28b_terminal_calls}->{len({(i, 28 - t - x - min(y, 28 - t - x), min(y, 28 - t - x), min(ty, min(y, 28 - t - x))) for k, x, y, z, tx, ty, tz in suggest_keys(28, 10) for c in range(min(6, 28 - k - x) + 1) for a in range(min(6 - c, 28 - k - x - c) + 1) if k + a + c + x + min(y, 28 - (k + a + c) - x) < 11 for t in (k + a + c,) for i in range(t + 1)})}",
        f"c3c_prefix_records_and_items: edges={base_edge_calls}->{post_prefix_edges} nonscalar_edges={base_nonscalar_edges}->{post_prefix_nonscalar} stage_item_unpacks={base_nonscalar_edges}->{post_stage_item_unpacks}",
    ]
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
