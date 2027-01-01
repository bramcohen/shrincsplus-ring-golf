"""Source-driven verification (against real src/Alias29CachedRows.lean and src/Alias29Check12G.lean)
and operation/byte model for Alias29CheckFast2752 (cut C3) across loads q = 7..28."""
from math import comb
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]

R_BITS = 720
R_VAL = 1 << R_BITS
W_BITS = 480
B_VAL = 1 << W_BITS
S_VAL = 1 << 192
R_MOD = S_VAL * S_VAL  # R_flat = S^2 = 2^384
ALL65 = (1 << (65 * W_BITS)) - 1
ONES = ALL65 // (B_VAL - 1)
MASK_ROUND = ONES * ((1 << (W_BITS - 192)) - 1)
PADDED_LO_MULT = ((1 << (6 * W_BITS)) - 1) // (B_VAL - 1)
PADDED_HI_MULT = ((1 << (11 * W_BITS)) - 1) // (B_VAL - 1)
MERGE_MULT = ((1 << (66 * W_BITS)) - 1) // (B_VAL - 1)
MASK_11 = sum((S_VAL - 1) * (R_MOD ** i) for i in range(11))
DENOM = (1020 ** 4) * (6120 ** 3)
ZM = (1 << 18) * 4992 * 2160 - (36 * 614407 + 512 * 36 * 82 + 512 * 4992 * 6 * 2)


def ceil_div(x, y):
    return (x + y - 1) // y if x > 0 else 0


def radix_b(b):
    return 255 if b < 2 else (1445 if b < 8 else 2025)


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


def verify_bignum_identities():
    """Verify trinomial choose and degree-6 univariate poly against 584,641-bit bignums."""
    pair1 = 1 + R_VAL + (R_VAL << (R_BITS * 28))
    for n_exp in (0, 1, 7, 14, 28):
        big = pair1 ** n_exp
        for c in range(n_exp + 1):
            for a in range(n_exp + 1 - c):
                got = (big >> (R_BITS * (a + 29 * c))) & (R_VAL - 1)
                exp = comb(n_exp, a + c) * comb(a + c, a)
                assert got == exp, (n_exp, a, c, got, exp)

    test_cases = [
        (28, 0, 0, 0, 0, 1, 4096),
        (18, 5, 5, 1, 1, 16, 4096 * 15),
        (15, 4, 6, 1, 0, 63, 8192 * 31),
        (12, 1, 1, 1, 1, 2017, 131072 * 63),
        (0, 5, 5, 1, 1, 64, 4096 * 63),
    ]
    max_ab_bits = 0
    for n, y, z, ty, tz, p, d_val in test_cases:
        assert ty <= y and tz <= z and n + y + z <= 28
        r29 = 1 << (R_BITS * 29)
        pair_d1 = 1 + (d_val // 2048) * (R_VAL + r29)
        pair_d2 = 1 + (d_val // 1024) * (R_VAL + r29)
        pair_p = 1 + p * (R_VAL + r29)
        big_v = (
            ((1 + (d_val // 2048) * r29) ** (y - ty))
            * ((1 + (d_val // 1024) * r29) ** ty)
            * (pair_d1 ** (z - tz))
            * (pair_d2 ** tz)
            * (pair_p ** n)
        )
        fast_map, max_sc = poly_deg6_coef(n, y, z, ty, tz, p, d_val)
        max_ab_bits = max(max_ab_bits, max_sc.bit_length())
        for c in range(7):
            for a in range(7 - c):
                got = (big_v >> (R_BITS * (a + 29 * c))) & (R_VAL - 1)
                assert got == fast_map[a, c], (n, y, z, ty, tz, a, c)
    return max_ab_bits


def verify_real_src_rollout(src):
    """Parse real Alias29CachedRows.lean, Alias29IntegerBase.lean, and Alias29Check12G.lean,
    verifying every groupDebt prefix-record evaluation across d=0..10 and all 6 certified finishAt values."""
    pat = re.compile(
        r"\.entry\s*⟨(true|false),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩\s*\((-?0x[0-9a-fA-F]+|-?\d+):Int\)"
    )
    known = {}
    for m in pat.finditer((src / "Alias29CachedRows.lean").read_text()):
        key = (
            m.group(1) == "true",
            int(m.group(2)),
            int(m.group(3)),
            int(m.group(4)),
            int(m.group(5)),
            int(m.group(6)),
            int(m.group(7)),
        )
        known[key] = int(m.group(8), 0)
    assert len(known) == 978, len(known)

    base_txt = (src / "Alias29IntegerBase.lean").read_text()
    cell_num_map = {}
    for m in re.finditer(r"\|\s*(\d+),(\d+)\s*=>\s*(?:if sq then (\d+) else (\d+)|(\d+))", base_txt):
        k_i, r_i = int(m.group(1)), int(m.group(2))
        if m.group(5) is not None:
            v = int(m.group(5))
            cell_num_map[k_i, r_i, False] = v
            cell_num_map[k_i, r_i, True] = v
        else:
            cell_num_map[k_i, r_i, True] = int(m.group(3))
            cell_num_map[k_i, r_i, False] = int(m.group(4))

    def cell_num(k, r, sq):
        if k >= 4:
            return DENOM
        return cell_num_map.get((k, r, sq), DENOM)

    def field136(x, j):
        return (x >> (136 * j)) & ((1 << 136) - 1)

    def grid_val(b, s, m_idx, k, a, c):
        v = known[(False, b, s, 2 if a + c == 0 else m_idx, k, a, c)]
        return v if v >= 0 else 0

    def marked_val(b, s, d_idx, k, a, c):
        v = known[(True, b, s, d_idx, k, a, c)]
        return v if v >= 0 else 0

    item_cache = {}

    def get_item(b, s, k, a, c, i):
        key = (b, s, k, a, c, i)
        if key in item_cache:
            return item_cache[key]
        if k + a + c >= 7 or k == 0 or i == 0:
            if k + a + c >= 7:
                r256 = 1 << 256
                e_v = (122 + 6 * r256) if s == 0 else ((60 + 4 * r256) if s == 1 else 0)
                l_v = (104 + 24 * r256) if s < 3 else ((48 + 16 * r256) if s == 3 else 0)
                full_v = ((15 + r256) ** k) * (e_v ** a) * (l_v ** c)
                sc = (full_v >> (256 * i)) & (r256 - 1)
            elif k == 0:
                sc = 0 if (a == 0 or s != 0) else field136(marked_val(b, s, 4, 0, a, c), i)
            else:
                g2 = grid_val(b, s, 2, k, a, c)
                sc = sum(field136(g2, j) for j in range(12))
            res = ("scalar", sc)
        else:
            g0 = grid_val(b, s, 0, k, a, c)
            g2 = grid_val(b, s, 2, k, a, c)
            a_row = sum(field136(g0, i * 12 + (11 - j)) << (W_BITS * j) for j in range(12))
            r2_row = sum(field136(g2, i * 12 + (11 - j)) << (W_BITS * j) for j in range(12))
            c_row = r2_row - a_row
            g_mass = sum(field136(g2, i * 12 + j) for j in range(12))
            exc = 0 if (i == 0 or a + c == 0) else 2048 * (
                field136(marked_val(b, s, 1, k, a, c), i)
                + field136(marked_val(b, s, 2, k, a, c), i)
                + field136(marked_val(b, s, 3, k, a, c), i)
            )
            m_sum = sum((c_row >> (W_BITS * r)) & (B_VAL - 1) for r in range(12))
            res = ("nonscalar", a_row, c_row, g_mass, exc, m_sum, g_mass + exc)
        item_cache[key] = res
        return res

    def scalar_val(b, s, k, a, c, i):
        it = get_item(b, s, k, a, c, i)
        return it[1] if it[0] == "scalar" else it[6]

    def divisor_val(b, k, a, c):
        t = k + a + c
        if t >= 7:
            return 16 ** t
        return ((16 * radix_b(b)) ** t) * radix_b(b) * (1 if k == 0 else 2048)

    def padded_val(x):
        return (
            (x & (B_VAL - 1)) * PADDED_LO_MULT
            + (x << (6 * W_BITS))
            + (((x >> (65 * W_BITS)) * PADDED_HI_MULT) << (72 * W_BITS))
        )

    def lane_val(n, x_mat, v_pad):
        return ((x_mat * v_pad) >> (W_BITS * n)) & ALL65

    def finish_triple(flat, zero, many):
        rnd = ((many + ONES * (S_VAL - 1)) >> 192) & MASK_ROUND
        return ((rnd + ONES * flat) << W_BITS) + ceil_div(zero, S_VAL) + flat

    def amount_val(k, l, z, h, sq):
        t0, t1, t2, t3, t4 = (cell_num(k, idx, sq) for idx in range(5))
        tickets = [6] * l + [24] * max(0, z - h) + [48] * h
        for p in reversed(tickets):
            q_comp = 2048 - p
            t0, t1, t2, t3, t4 = (
                q_comp * t0 + p * t1,
                q_comp * t1 + p * t2,
                q_comp * t2 + p * t3,
                q_comp * t3 + p * t4,
                2048 * t4,
            )
        return t0

    def terminal_val(u, q, k, l, z, h):
        u_fac = 745 if u == 16 else (820 if u == 32 else 828)
        top_v = 39 * 135 * (255 ** 15) * 16773 * 4002 * u_fac * q * 16 * 25
        bot_v = (1 << 96) * 29 * ZM * u * 78 * max(k, 1)
        m_num = amount_val(k, l, z, h, False)
        d_num = amount_val(k, l, z, h, True) * top_v * (1 << 16)
        t_den = DENOM * (2048 ** (l + z))
        res = 0
        for r in range(66):
            m_prod = m_num * bot_v * (1 << r)
            if r == 0 or k == 0:
                pt = ceil_div(m_num * S_VAL, t_den)
            elif 2 * d_num <= m_prod:
                pt = ceil_div(d_num * S_VAL, bot_v * (1 << r) * t_den)
            else:
                pt = ceil_div((4 * d_num - m_prod) * m_num * S_VAL, 4 * d_num * t_den)
            res += pt << (W_BITS * r)
        return res

    def build_prefix_record(j, b, s, k, a, c, x, y, tx, ty, q, f_lookup):
        t = k + a + c
        rem = min(y, q - t - x)
        tz = min(ty, rem)
        d_sum = z_sum = h_sum = o_cnt = l_sum = j_sum = v_pack = 0
        for i in range(t + 1):
            w = f_lookup(i, t - i, x, rem, 0, tx, tz)
            val = w & (B_VAL - 1)
            it = get_item(b, s, k, a, c, i)
            if it[0] == "scalar":
                d_i = it[1] * val
                z_i = h_i = l_i = j_i = 0
            else:
                _, a_row, c_row, g_mass, exc, m_sum, _ = it
                d_i = exc * val
                n_sh = 18 - a - c
                v = padded_val(w)
                if c_row == 0 or j < 8:
                    z_i = g_mass * val
                    h_i = 0
                    l_i = lane_val(n_sh + 1, a_row * B_VAL + c_row, v)
                    j_i = 0
                else:
                    other = f_lookup(i, t - i, x, rem, 1 if j < 10 else 0, tx, tz)
                    z_i = (g_mass - m_sum) * val
                    h_i = m_sum * (other & (B_VAL - 1))
                    l_i = lane_val(n_sh, a_row, v)
                    j_i = lane_val(n_sh + 1, c_row, padded_val(other))
            d_sum += d_i
            z_sum += z_i
            h_sum += h_i
            o_cnt += h_i & 1
            l_sum += l_i
            j_sum += j_i
            v_pack += ((S_VAL - (d_i % S_VAL)) % S_VAL) * (R_MOD ** i)
        return (d_sum, z_sum, h_sum, o_cnt, l_sum, j_sum, v_pack)

    def eval_edge_ref(j, b, s, k, a, c, i, m_mul, f_fn):
        w = f_fn(0)
        val = w & (B_VAL - 1)
        it = get_item(b, s, k, a, c, i)
        if it[0] == "scalar":
            return (ceil_div(it[1] * m_mul * val, S_VAL), 0, 0)
        _, a_row, c_row, g_mass, exc, m_sum, _ = it
        fl = ceil_div(exc * m_mul * val, S_VAL)
        n_sh = 18 - a - c
        v = padded_val(w)
        if c_row == 0 or j < 8:
            return (fl, m_mul * g_mass * val, m_mul * lane_val(n_sh + 1, a_row * B_VAL + c_row, v))
        other = f_fn(1 if j < 10 else 0)
        return (
            fl,
            m_mul * (g_mass - m_sum) * val + ceil_div(m_mul * m_sum * (other & (B_VAL - 1)), 2),
            m_mul * lane_val(n_sh, a_row, v)
            + ceil_div(m_mul, 2) * lane_val(n_sh + 1, c_row, padded_val(other)),
        )

    q = 12
    u_init = [
        ceil_div(amount_val(k, 0, q - k, 0, False) * S_VAL, DENOM * (2048 ** (q - k)))
        for k in range(q + 1)
    ]
    term_cache = {}

    def stop12(k, x, y, z, _h, _tx, tz):
        key = (k, q - k - x - y - z, z, tz)
        if key not in term_cache:
            term_cache[key] = terminal_val(16, q, *key)
        return term_cache[key]

    real_groupdebt_checks = 0

    def step_stage(u_stage, j, u_vec, f_lookup):
        nonlocal real_groupdebt_checks
        b = shape_j(j)
        s = start_uj(u_stage, j)
        d_val = den_ub(u_stage, j)
        p_num = num_ub(u_stage, j)
        pt_cache = {}

        def get_pt(k, a, c):
            if (k, a, c) not in pt_cache:
                tot = sum(scalar_val(b, s, k, a, c, i) * u_vec[i] for i in range(k + a + c + 1))
                pt_cache[k, a, c] = ceil_div(tot, divisor_val(b, k, a, c))
            return pt_cache[k, a, c]

        rare_vec = []
        for k in range(min(10, q) + 1):
            n_rem = q - k
            if n_rem < 7:
                rare_vec.append(0)
            else:
                rv = 0
                for c in range(1 if s == 4 else n_rem + 1):
                    for a in range(1 if s >= 2 else n_rem - c + 1):
                        if a + c >= 7 and not blocked_sac(s, a, c):
                            tr = comb(n_rem, a + c) * comb(a + c, a)
                            rv += ceil_div(tr * get_pt(k, a, c), 2048 ** (a + c))
                rare_vec.append(rv)

        rec_cache = {}
        out_f = {}
        ks = suggest_keys(q, j) if j > 0 else [(k, 0, 0, 0, 0, 0, 0) for k in range(min(10, q) + 1)]
        for k, x, y, z, tx, ty, tz in ks:
            n_free = q - k - x - y - z
            pmap, _ = poly_deg6_coef(n_free, y, z, ty, tz, p_num, d_val)
            busy = rare_vec[k] * (1 << (3 * tx + 2 * ty + tz))
            t_flat = t_zero = t_many = 0
            for c in range(1 if s == 4 else min(6, q - k - x) + 1):
                for a in range(1 if s >= 2 else min(6 - c, min(n_free + z, q - k - x - c)) + 1):
                    p = pmap[a, c]
                    if p == 0 or blocked_sac(s, a, c):
                        continue
                    t = k + a + c
                    rem = min(y, q - t - x)
                    tz_in = min(ty, rem)
                    d_pow = d_val ** (a + c)
                    if t + x + rem >= 11:
                        t_flat += ceil_div(p * get_pt(k, a, c), d_pow) * (1 << (2 * tx + tz_in))
                    else:
                        pkey = (k, x, y, tx, ty, a, c)
                        if pkey not in rec_cache:
                            rec_cache[pkey] = build_prefix_record(
                                j, b, s, k, a, c, x, y, tx, ty, q, f_lookup
                            )
                        d_sum, z_sum, h_sum, o_cnt, l_sum, j_sum, v_pack = rec_cache[pkey]
                        m_mul = ceil_div(p * S_VAL, d_pow * divisor_val(b, k, a, c))
                        e_corr = (((m_mul % S_VAL) * v_pack) & MASK_11) % (R_MOD - 1)
                        fl = (m_mul * d_sum + e_corr) // S_VAL
                        ze = m_mul * z_sum + (m_mul * h_sum + (m_mul & 1) * o_cnt) // 2
                        ma = m_mul * l_sum + ((m_mul + 1) // 2) * j_sum

                        r_fl = r_ze = r_ma = 0
                        for i in range(t + 1):
                            ef, ez, em = eval_edge_ref(
                                j,
                                b,
                                s,
                                k,
                                a,
                                c,
                                i,
                                m_mul,
                                lambda h, i_c=i: f_lookup(i_c, t - i_c, x, rem, h, tx, tz_in),
                            )
                            r_fl += ef
                            r_ze += ez
                            r_ma += em
                        assert (fl, ze, ma) == (r_fl, r_ze, r_ma), (j, pkey, z, tz)
                        real_groupdebt_checks += 1
                        t_flat += fl
                        t_zero += ze
                        t_many += ma
            out_f[(k, x, y, z, tx, ty, tz)] = finish_triple(busy + t_flat, t_zero, t_many)

        out_u = []
        for k in range(q + 1):
            n_rem = q - k
            tot_b = 0
            for c in range(1 if s == 4 else n_rem + 1):
                for a in range(1 if s >= 2 else n_rem - c + 1):
                    if not blocked_sac(s, a, c):
                        tr = comb(n_rem, a + c) * comb(a + c, a)
                        tot_b += ceil_div(tr * get_pt(k, a, c), 2048 ** (a + c))
            out_u.append(tot_b)
        return out_u, out_f

    u_cur = u_init
    f_cur = stop12
    u9 = f9 = None
    f_dict = {}
    for d in range(11):
        j = 10 - d
        if d == 9:
            u9, f9 = u_cur, f_cur
        u_cur, f_dict = step_stage(16, j, u_cur, f_cur)
        f_cur = (lambda fd: (lambda k, x, y, z, tx, ty, tz: fd[(k, x, y, z, tx, ty, tz)]))(f_dict)

    def run_with(u_w, u11, f11_dict):
        out = {}
        for r in (0, 16):
            tot = 0
            for k in range(q + 1):
                val = (u11[k] * MERGE_MULT) if k >= 11 else f11_dict[(k, 0, 0, 0, 0, 0, 0)]
                tot += comb(q, k) * ((u_w - 1) ** (q - k)) * ((val >> (W_BITS * r)) & (B_VAL - 1))
            out[r] = tot
        return out

    results = {16: run_with(16, u_cur, f_dict)}
    for u_w in (32, 64):
        u10_w, f10_d = step_stage(u_w, 1, u9, f9)
        f10_fn = (lambda fd: (lambda k, x, y, z, tx, ty, tz: fd[(k, x, y, z, tx, ty, tz)]))(f10_d)
        u11_w, f11_d = step_stage(u_w, 0, u10_w, f10_fn)
        results[u_w] = run_with(u_w, u11_w, f11_d)

    g12_txt = (src / "Alias29Check12G.lean").read_text()
    cert = re.findall(r"finishAt\s+(16|32|64)\s+12\s+(0|16)\s*=\s*(\d+)", g12_txt)
    assert len(cert) == 6, len(cert)
    for u_s, r_s, v_s in cert:
        u_i, r_i, v_i = int(u_s), int(r_s), int(v_s)
        assert results[u_i][r_i] == v_i, (u_i, r_i, results[u_i][r_i], v_i)

    return len(known), real_groupdebt_checks, len(cert)


def main():
    src = ROOT / "src"
    max_ab_bits = verify_bignum_identities()
    n_known, n_gd_checks, n_cert = verify_real_src_rollout(src)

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
        for d in range(10):
            j = 10 - d
            s = start_uj(16, j)
            for k in range(q + 1):
                c_hi = 1 if s == 4 else (q - k + 1)
                for c in range(c_hi):
                    a_hi = 1 if s >= 2 else (q - k - c + 1)
                    for a in range(a_hi):
                        if not blocked_sac(s, a, c):
                            base_584k_pows += 1
                            if q == 28 and d == 0:
                                check28b_584k_pows += 1

        for d in range(10):
            j = 10 - d
            u = 16
            s = start_uj(u, j)
            d_val = den_ub(u, j)
            p_num = num_ub(u, j)
            ks = suggest_keys(q, j)

            post_rare_calls += min(10, q) + 1

            for k in range(1, min(6, q) + 1):
                for c in range(1 if s == 4 else (7 - k)):
                    for a in range(1 if s >= 2 else (7 - k - c)):
                        if not blocked_sac(s, a, c):
                            post_stage_item_unpacks += k + a + c

            seen_prefixes = set()
            seen_stage0_terminals = set()

            for k, x, y, z, tx, ty, tz in ks:
                n = q - k - x - y - z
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
                max_ab_bits = max(max_ab_bits, max(poly_map.values()).bit_length())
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
                        n_edges = t + 1
                        nonsc = t if (t < 7 and k > 0) else 0
                        base_edge_calls += n_edges
                        base_nonscalar_edges += nonsc
                        if d == 0:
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

    check28b_unique_terminals = len(
        {
            (i, 28 - t - x - min(y, 28 - t - x), min(y, 28 - t - x), min(ty, min(y, 28 - t - x)))
            for k, x, y, z, tx, ty, tz in suggest_keys(28, 10)
            for c in range(min(6, 28 - k - x) + 1)
            for a in range(min(6 - c, 28 - k - x - c) + 1)
            if k + a + c + x + min(y, 28 - (k + a + c) - x) < 11
            for t in (k + a + c,)
            for i in range(t + 1)
        }
    )

    lines = [
        f"closure_inventory: total_files={len(ac_files)} total_bytes={sum(p.stat().st_size for p in ac_files)} bf_files={len(bf_files)} bf_bytes={bf_bytes} subtree_q_theorems={q_decide_count}",
        f"real_src_verification: cached_rows_parsed={n_known} real_groupdebt_checks={n_gd_checks} certified_finish12_checks={n_cert}",
        f"c3a_zero_bignum_poly_and_rare: pow584k_calls={base_584k_pows}->0 check28b_pow584k={check28b_584k_pows}->0 max_deg6_scalar_bits={max_ab_bits} rare_calls={base_rare_calls}->{post_rare_calls}",
        f"c3b_stage0_terminal_memo: stage0_terminal_calls={base_stage0_terminal_calls}->{post_stage0_terminal_keys} check28b_terminal_calls={check28b_terminal_calls}->{check28b_unique_terminals}",
        f"c3c_prefix_records_and_items: edges={base_edge_calls}->{post_prefix_edges} nonscalar_edges={base_nonscalar_edges}->{post_prefix_nonscalar} stage_item_unpacks={base_nonscalar_edges}->{post_stage_item_unpacks}",
    ]
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
