"""Source-driven algebraic verification (against real src/Alias29FastRows.lean,
src/Alias29ContactsPairBare.lean, src/Alias29ContactsPairTape.lean,
src/Alias29ContactsPairTapeEnd.lean, and src/Uniform2754ChainCompactHighFast.lean)
and operation/bit-width model for PairedHighFast2752 (Step9, MediumStep*, Q{30,34,44}B*)."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]


def parse_src_parameters(src):
    """Parse real radix, slot constants, and cellInt/cellDen directly from src/."""
    fast_rows_txt = (src / "Alias29FastRows.lean").read_text()
    m_rad = re.search(
        r"def radix \(b : Nat\) := if b < 2 then (\d+) else if b < 8 then (\d+) else (\d+)",
        fast_rows_txt,
    )
    assert m_rad is not None
    rad_lt2, rad_lt8, rad_ge8 = (int(m_rad.group(1)), int(m_rad.group(2)), int(m_rad.group(3)))
    assert (rad_lt2, rad_lt8, rad_ge8) == (255, 1445, 2025)

    bare_txt = (src / "Alias29ContactsPairBare.lean").read_text()
    m_slot = re.search(
        r"\(if v then (\d+) else (\d+)\) \+\s*"
        r"\(if j=0 then (\d+)\+(\d+)\*X else if j=1 then (\d+)\+(\d+)\*X "
        r"else if j=2 then (\d+)\+(\d+)\*X else (\d+)\+(\d+)\*X\)",
        bare_txt,
    )
    assert m_slot is not None
    slot_consts = tuple(int(m_slot.group(idx)) for idx in range(1, 11))
    assert slot_consts == (0, 32, 30, 2, 28, 4, 24, 8, 16, 16)

    tape_end_txt = (src / "Alias29ContactsPairTapeEnd.lean").read_text()
    m_den = re.search(r"def cellDen : Nat := (\d+)\*(\d+)\^3\*(\d+)\^3", tape_end_txt)
    assert m_den is not None
    cell_den = int(m_den.group(1)) * (int(m_den.group(2)) ** 3) * (int(m_den.group(3)) ** 3)
    cell_int_map = {}
    for m in re.finditer(r"\|\s*(\d+),(\d+)\s*=>\s*if i then (\d+) else (\d+)", tape_end_txt):
        k_i, r_i = int(m.group(1)), int(m.group(2))
        cell_int_map[k_i, True, r_i] = int(m.group(3))
        cell_int_map[k_i, False, r_i] = int(m.group(4))
    assert len(cell_int_map) == 32

    return (rad_lt2, rad_lt8, rad_ge8), slot_consts, cell_den, cell_int_map


def make_tape_functions(rad_triple, slot_consts, cell_den, cell_int_map):
    rad0, rad1, rad2 = rad_triple
    v_true_off, v_false_off, c0, m0, c1, m1, c2, m2, c3, m3 = slot_consts

    def radix_b(b):
        return rad0 if b < 2 else (rad1 if b < 8 else rad2)

    def starts_ub(u, b):
        if b == 0:
            return 4
        if b == 1:
            return 3 if u == 16 else (2 if u == 32 else 1)
        return 0

    def fall(n, k):
        cur = 1
        for j in range(k):
            cur = (n - j) * cur if n >= j else 0
        return cur

    def round_up(x, d):
        return (x + d - 1) // d if x > 0 else 0

    def slot_lin(v, j):
        base = v_true_off if v else v_false_off
        if j == 0:
            return (base + c0, m0)
        if j == 1:
            return (base + c1, m1)
        if j == 2:
            return (base + c2, m2)
        return (base + c3, m3)

    def active_lin(start, v, j):
        return (0, 0) if j < start else slot_lin(v, j)

    def ask_lin(start, v, s, j):
        if not s:
            return (2, 0)
        if j < start:
            return (0, 0)
        a0, a1 = slot_lin(v, j)
        return (128 * (16 + a0), 128 * a1)

    def bare_charge(start, d, e, wide, v, y_var, i_b, a_b, c_b, r_b):
        h = (2 if i_b else 0) + (2 if a_b else 0)
        l = (2 if c_b else 0) + (2 if r_b else 0)
        fee = fall(d, l + h) if wide else fall(d - e, l) * fall(e, h)
        if fee == 0:
            return 0
        seats = 1
        for flag_b, j in ((i_b, 0), (a_b, 1), (c_b, 2), (r_b, 3)):
            s0, s1 = ask_lin(start, v, flag_b, j)
            seats *= s0 + s1 * y_var
        if seats == 0:
            return 0
        u01 = active_lin(start, v, 0)[0] + active_lin(start, v, 1)[0] + (
            active_lin(start, v, 0)[1] + active_lin(start, v, 1)[1]
        ) * y_var
        v23 = active_lin(start, v, 2)[0] + active_lin(start, v, 3)[0] + (
            active_lin(start, v, 2)[1] + active_lin(start, v, 3)[1]
        ) * y_var
        if wide:
            free = (u01 + v23) ** max(0, d - (l + h))
        else:
            free = (v23 ** max(0, d - e - l)) * (u01 ** max(0, e - h))
        return fee * free * seats

    def bare_claim(start, d, e, wide, y_var, i_b, tag):
        tot = 0
        for a_b in (True, False):
            for c_b in (True, False):
                for r_b in (True, False):
                    zf = bare_charge(start, d, e, wide, False, y_var, i_b, a_b, c_b, r_b)
                    zt = bare_charge(start, d, e, wide, True, y_var, i_b, a_b, c_b, r_b)
                    if i_b or a_b or c_b or r_b:
                        val = (zf + zt) if tag == 2 else 0
                    else:
                        assert zf >= zt
                        val = (8 * zt) if tag == 0 else ((4 * (zf - zt)) if tag == 1 else 0)
                    tot += val
        return tot

    def bare_run(start, k, d, e, wide, y_var, i_b, tag):
        return ((15 + y_var) ** k) * bare_claim(start, d, e, wide, y_var, i_b, tag)

    def full_entry_big(u, b, k, d, e, wide, i_b, x_var):
        y_var = x_var ** 6
        st = starts_ub(u, b)
        p0 = bare_run(st, k, d, e, wide, y_var, i_b, 0)
        p1 = bare_run(st, k, d, e, wide, y_var, i_b, 1)
        p2 = bare_run(st, k, d, e, wide, y_var, i_b, 2)
        z = p0 + (x_var ** 2) * p1 + (x_var ** 4) * p2
        return (radix_b(b) ** (k + d + 1)) * (1 + x_var) * z

    # Exact Tape.size, tag, lift, code, clipped, enter, finish from Alias29ContactsPairTape{,End}.lean
    def size_j(j):
        if j == 0:
            return 0
        if j <= 3:
            return 1
        if j <= 5:
            return 2
        if j <= 7:
            return 3
        return 4

    def tag_j(j):
        if j <= 3:
            return max(0, j - 1)
        if j <= 5:
            return j - 3
        if j <= 7:
            return j - 5
        return 2

    def lift_nt(n, t):
        if 4 <= n:
            return 2
        if 2 <= n:
            return max(1, t)
        return t

    def code_at(a, t):
        if a == 0:
            return 0
        if a == 1:
            return t + 1
        if a == 2:
            return t + 3
        if a == 3:
            return t + 5
        return 8

    def clipped_ndy(n, d, y):
        z = min(size_j(y), max(0, n - d))
        return code_at(z, lift_nt(z, 0 if z == 0 else tag_j(y)))

    def enter_ast(a, s, t):
        if a <= 1:
            return 0
        if a == 2:
            return 0 if (s < 2 and t != 4) else 2 * t
        if a == 3:
            return 2 * t if s < 2 else 2
        return 1

    def broad_rates(n):
        if n <= 1:
            return [16] * n
        out = [16]
        t = 2
        for _ in range(n):
            out.append(4 if t == 0 else 8)
            t = max(0, t - 1)
        return out

    def end_rates(n, y, z):
        sz_y, tg_y = size_j(y), tag_j(y)
        sz_z, tg_z = size_j(z), tag_j(z)
        rem = max(0, n - sz_y - sz_z)
        return (
            ([16] if tg_y == 2 else [])
            + [4] * (sz_z - min(tg_z, sz_z))
            + [8] * min(tg_z, sz_z)
            + [4 if sz_z == 4 else 1] * rem
        )

    def cell_int(k, i_b, r):
        if k >= 4 or r >= 4:
            return cell_den
        return cell_int_map.get((k, i_b, r), cell_den)

    def charge_int(k, i_b, lst):
        dp = [cell_int(k, i_b, r) for r in range(5)]
        for j in reversed(lst):
            dp = [(2048 - 6 * j) * dp[r] + 6 * j * dp[min(4, r + 1)] for r in range(5)]
        return dp[0]

    def mass_nyzp(n, y, z, p):
        def part(t, r, a):
            u = min(t, r)
            o = 1 if t == 2 else 0
            return (
                (r - u) * (enter_ast(a, 0, 1) ** p)
                + (u - o) * (enter_ast(a, 0, 2) ** p)
                + o * (enter_ast(a, 0, 4) ** p)
            )

        rem = max(0, n - size_j(y) - size_j(z))
        return (
            part(tag_j(y), size_j(y), 2)
            + part(tag_j(z), size_j(z), 3)
            + rem * ((2 if size_j(z) == 4 else 1) ** p)
        )

    finish_cache = {}

    def finish_rate(q, w, f, k, x, y, z):
        key = (q, w, f, k, 0 if w else x, 0 if w else y, 0 if w else z)
        if key in finish_cache:
            return finish_cache[key]
        n = max(0, q - k - size_j(x))
        n_qk = max(0, q - k)
        lst = broad_rates(n_qk) if w else end_rates(n, y, z)
        if f == 2:
            if w:
                g = 64 * n_qk * max(0, n_qk - 1)
            else:
                g = max(0, (mass_nyzp(n, y, z, 1) ** 2) - mass_nyzp(n, y, z, 2))
        elif f == 1:
            g = 2048 ** 2
        else:
            g = 0
        num = g * charge_int(k, f == 2, lst) * (1 << 192)
        den = (2048 ** 2) * ((2048 ** len(lst)) * cell_den)
        val = round_up(num, den)
        finish_cache[key] = val
        return val

    def guarded_rate(q, w, f, k, x, y, z):
        def a_fn(g):
            return finish_rate(q, True, g, k, 0, 0, 0) if w else finish_rate(q, False, g, k, x, y, z)

        return max(a_fn(0), a_fn(1)) if f == 1 else a_fn(f)

    def reduced_gain_finish(q, f):
        f_eff = 1 if f == 2 else f

        def g_fn(o_b, t, s):
            g_idx = 2 if o_b else (1 if (f_eff != 0 or t == 2) else 0)
            return guarded_rate(q, True, g_idx, s, 0, 0, 0)

        return g_fn

    def local_gain_finish(q, f, a_sum, x, r_y):
        f_eff = 1 if f == 2 else f

        def g_fn(o_b, t, s):
            r = min(4, max(0, a_sum - s))
            g_idx = 2 if o_b else (1 if (f_eff != 0 or t == 2) else 0)
            return guarded_rate(q, 6 <= s, g_idx, s, code_at(r, lift_nt(r, t)), x, r_y)

        return g_fn

    return {
        "radix_b": radix_b,
        "starts_ub": starts_ub,
        "fall": fall,
        "round_up": round_up,
        "slot_lin": slot_lin,
        "active_lin": active_lin,
        "ask_lin": ask_lin,
        "bare_claim": bare_claim,
        "full_entry_big": full_entry_big,
        "size_j": size_j,
        "clipped_ndy": clipped_ndy,
        "reduced_gain_finish": reduced_gain_finish,
        "local_gain_finish": local_gain_finish,
    }


def poly_mul_lin(p, a0, a1):
    n = len(p)
    out = [0] * (n + 1)
    for idx, c in enumerate(p):
        if c:
            out[idx] += a0 * c
            out[idx + 1] += a1 * c
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(p, q):
    m = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(m)]


def poly_sub_nat(p, q):
    """Exact Nat polynomial subtraction with term-by-term domination assertion (chargePoly_true_le_false)."""
    m = max(len(p), len(q))
    out = []
    for i in range(m):
        pi = p[i] if i < len(p) else 0
        qi = q[i] if i < len(q) else 0
        assert pi >= qi, (i, pi, qi)
        out.append(pi - qi)
    return out


def claim_poly_1d(tf, start, d, e, wide, i_b, tag):
    """Exact 1D Nat polynomial in Y of degree <= d (length <= d + 1) for Bare.claim."""
    fall = tf["fall"]
    ask_lin = tf["ask_lin"]
    active_lin = tf["active_lin"]
    tot = [0]
    for a_b in (True, False):
        for c_b in (True, False):
            for r_b in (True, False):
                h = (2 if i_b else 0) + (2 if a_b else 0)
                l = (2 if c_b else 0) + (2 if r_b else 0)
                fee = fall(d, l + h) if wide else fall(d - e, l) * fall(e, h)
                if fee == 0:
                    continue

                def z_poly(v):
                    p = [fee]
                    for flag_b, j in ((i_b, 0), (a_b, 1), (c_b, 2), (r_b, 3)):
                        s0, s1 = ask_lin(start, v, flag_b, j)
                        if s0 == 0 and s1 == 0:
                            return [0]
                        p = poly_mul_lin(p, s0, s1)
                    u0 = active_lin(start, v, 0)[0] + active_lin(start, v, 1)[0]
                    u1 = active_lin(start, v, 0)[1] + active_lin(start, v, 1)[1]
                    v0 = active_lin(start, v, 2)[0] + active_lin(start, v, 3)[0]
                    v1 = active_lin(start, v, 2)[1] + active_lin(start, v, 3)[1]
                    if wide:
                        for _ in range(d - (l + h)):
                            p = poly_mul_lin(p, u0 + v0, u1 + v1)
                    else:
                        for _ in range(d - e - l):
                            p = poly_mul_lin(p, v0, v1)
                        for _ in range(e - h):
                            p = poly_mul_lin(p, u0, u1)
                    return p

                if i_b or a_b or c_b or r_b:
                    if tag == 2:
                        tot = poly_add(tot, poly_add(z_poly(False), z_poly(True)))
                else:
                    if tag == 0:
                        tot = poly_add(tot, [8 * x for x in z_poly(True)])
                    elif tag == 1:
                        diff = poly_sub_nat(z_poly(False), z_poly(True))
                        tot = poly_add(tot, [4 * x for x in diff])
    assert len(tot) <= d + 1, (start, d, e, wide, i_b, tag, len(tot))
    return tot


def build_h_table(g_fn, max_n):
    h_tab = {}
    for t in range(3):
        row = [g_fn(False, t, m) + g_fn(True, t, m) for m in range(max_n + 1)]
        rows_k = [tuple(row)]
        for _k in range(1, max_n + 1):
            row = [15 * row[m] + row[m + 1] for m in range(len(row) - 1)]
            rows_k.append(tuple(row))
        h_tab[t] = tuple(rows_k)
    return h_tab


def forward_pack(s, x_fn, m):
    cur = 0
    for j in range(m):
        cur = x_fn(j) + (cur << s)
    return cur


def backward_pack(s, x_fn, m):
    cur = 0
    for j in range(m):
        cur += x_fn(j) << (s * j)
    return cur


def broad_mass_big(n, e_var, l_var):
    f1 = 1 + e_var + l_var
    f2 = 1 + 2 * e_var + 2 * l_var
    f4 = 1 + 4 * e_var + 4 * l_var
    return (
        (f1 ** (n - min(4, n)))
        * (f2 ** (min(4, n) - min(2, n)))
        * (f4 ** min(2, n))
    )


def verify_against_real_src(tf):
    """Verify wide sharedCharge (q=73), Compact.costWide (1<<<560), Tile.arrival (10<=d<=12),
    and Tile.sharing (0<=e<=d<10) against real finish(73) and finish(44) gains from src/."""
    radix_b = tf["radix_b"]
    starts_ub = tf["starts_ub"]
    round_up = tf["round_up"]
    bare_claim = tf["bare_claim"]
    full_entry_big = tf["full_entry_big"]
    reduced_gain_finish = tf["reduced_gain_finish"]
    local_gain_finish = tf["local_gain_finish"]

    real_checks = 0

    # 1. Wide q = 73 verification on real finish(73) against BOTH 1.62-Mbit slab*forward AND Compact.costWide!
    for f in (0, 1, 2):
        g_fn = reduced_gain_finish(73, f)
        h_tab = build_h_table(g_fn, 73)
        flat_g = lambda j, gf=g_fn: gf((j % 2) == 1, (j % 6) // 2, j // 6)
        i_b = f == 2
        for u, b, k, d in ((16, 9, 4, 3), (16, 9, 10, 15), (16, 1, 20, 25), (64, 1, 33, 40)):
            s_bits = 365 + 20 * (k + d)
            m_len = (k + d + 1) * 6
            slab_val = full_entry_big(u, b, k, d, 0, True, i_b, 1 << s_bits)
            fwd_val = forward_pack(s_bits, flat_g, m_len)
            prod_big = slab_val * fwd_val
            slot_val = (prod_big >> (s_bits * (m_len - 1))) & ((1 << s_bits) - 1)
            unit_val = 8 * ((16 * radix_b(b)) ** (k + d + 1))
            ref_paid = round_up(slot_val, unit_val)

            # Compact.costWide (1 <<< 560) from Uniform2754ChainCompactHighFast.lean:
            p560 = (15 + (1 << 560)) ** k
            st = starts_ub(u, b)
            cw_tot = 0
            for t in range(3):
                w560 = p560 * bare_claim(st, d, 0, True, 1 << 560, i_b, t)
                for s_idx in range(k + d + 1):
                    fld = (w560 >> (560 * s_idx)) & ((1 << 560) - 1)
                    cw_tot += fld * (g_fn(False, t, s_idx) + g_fn(True, t, s_idx))
            cw_paid = round_up(cw_tot, 8 * (16 ** (k + d + 1)))

            # Our degree-<=d claimPoly + stepH15 scalar dot product:
            fast_tot = 0
            for t in range(3):
                cp = claim_poly_1d(tf, st, d, 0, True, i_b, t)
                hk = h_tab[t][k]
                fast_tot += sum(c * hk[m] for m, c in enumerate(cp))
            fast_paid = round_up(fast_tot, 8 * (16 ** (k + d + 1)))

            assert ref_paid == cw_paid == fast_paid, (f, u, b, k, d, ref_paid, cw_paid, fast_paid)
            real_checks += 1

    # 2. Tile.arrival (wide = false, actual cutoff d in {10, 11, 12}, k in {0..5}) on real finish(44):
    g44_f2 = reduced_gain_finish(44, 2)
    h44_f2 = build_h_table(g44_f2, 18)
    flat_g44 = lambda j: g44_f2((j % 2) == 1, (j % 6) // 2, j // 6)
    for u, b, k, d in ((16, 10, 0, 10), (16, 6, 5, 12), (32, 1, 4, 11)):
        s_bits = 365 + 20 * (k + d)
        m_len = (k + d + 1) * 6
        slab_val = backward_pack(
            s_bits * m_len,
            lambda e: full_entry_big(u, b, k, d, e, False, True, 1 << s_bits),
            d + 1,
        )
        fwd_val = forward_pack(s_bits, flat_g44, m_len)
        prod_big = slab_val * fwd_val
        unit_val = 8 * ((16 * radix_b(b)) ** (k + d + 1))
        st = starts_ub(u, b)
        for e in range(d + 1):
            slot_e = (prod_big >> (s_bits * (m_len * e + (m_len - 1)))) & ((1 << s_bits) - 1)
            ref_e = round_up(slot_e, unit_val)
            fast_tot = sum(
                sum(c * h44_f2[t][k][m] for m, c in enumerate(claim_poly_1d(tf, st, d, e, False, True, t)))
                for t in range(3)
            )
            fast_e = round_up(fast_tot, 8 * (16 ** (k + d + 1)))
            assert ref_e == fast_e, (u, b, k, d, e)
            real_checks += 1

    # 3. Tile.sharing (wide = false, next = false, d < 10, k + d >= 7) on real local finish(44):
    for k, d, x, r_y in ((2, 7, 3, 5), (5, 9, 8, 8)):
        g_loc = local_gain_finish(44, 1, k + d, x, r_y)
        h_loc = build_h_table(g_loc, k + d + 1)
        flat_loc = lambda j, gl=g_loc: gl((j % 2) == 1, (j % 6) // 2, j // 6)
        s_bits = 365 + 20 * (k + d)
        m_len = (k + d + 1) * 6
        slab_val = backward_pack(
            s_bits * m_len,
            lambda e: full_entry_big(16, 6, k, d, e, False, False, 1 << s_bits),
            d + 1,
        )
        fwd_val = forward_pack(s_bits, flat_loc, m_len)
        prod_big = slab_val * fwd_val
        unit_val = 8 * ((16 * radix_b(6)) ** (k + d + 1))
        for e in range(d + 1):
            slot_e = (prod_big >> (s_bits * (m_len * e + (m_len - 1)))) & ((1 << s_bits) - 1)
            ref_e = round_up(slot_e, unit_val)
            fast_tot = sum(
                sum(c * h_loc[t][k][m] for m, c in enumerate(claim_poly_1d(tf, 0, d, e, False, False, t)))
                for t in range(3)
            )
            fast_e = round_up(fast_tot, 8 * (16 ** (k + d + 1)))
            assert ref_e == fast_e, (k, d, x, r_y, e)
            real_checks += 1

    return real_checks


def compute_dynamic_tile_sharing_counts(tf, q=44, b=10, k=0, d_cut=10):
    """Dynamically simulate checkLocal (b=10, 3 flags) and checkPair (3<=b<=9, 2 flags)
    using exact Tape.size and Tape.clipped from Alias29ContactsPairTape.lean."""
    size_j = tf["size_j"]
    clipped_ndy = tf["clipped_ndy"]
    y_lim = 1 if b <= 1 else 9
    z_lim = 1 if b <= 2 else 9

    base_local_sharing_calls = 0
    seen_local_fxrd = set()
    base_narrow_calls = 0
    seen_narrow_fd = set()

    for x in range(9):
        n = q - k - size_j(x)
        for f in range(3):
            for y in range(y_lim):
                for z in range(z_lim):
                    for d in range(d_cut):
                        base_narrow_calls += 1
                        seen_narrow_fd.add((f, d))
                        r = clipped_ndy(n, d, y)
                        assert r == y, (n, d, y, r)  # since n - d >= 44 - 0 - 4 - 9 = 31 >= 4!
                        for _e in range(d + 1):
                            base_local_sharing_calls += 1
                        seen_local_fxrd.add((f, x, r, d))

    return base_local_sharing_calls, len(seen_local_fxrd), base_narrow_calls, len(seen_narrow_fd)


def main():
    src = ROOT / "src"
    rad_triple, slot_consts, cell_den, cell_int_map = parse_src_parameters(src)
    tf = make_tape_functions(rad_triple, slot_consts, cell_den, cell_int_map)
    real_checks = verify_against_real_src(tf)

    ph_files = sorted(src.glob("Uniform2754PairedHigh*.lean"))
    ph_bytes = sum(p.stat().st_size for p in ph_files)
    tile_check_files = [
        p for p in ph_files
        if ("Q30" in p.stem or "Q34" in p.stem or "Q44" in p.stem) and "Bundle" not in p.stem
    ]
    bundle_files = [p for p in ph_files if "Bundle" in p.stem]
    step73_files = sorted(src.glob("Uniform2754PairedHighStep*.lean")) + sorted(
        src.glob("Uniform2754PairedHighS10K*.lean")
    )
    med50_files = sorted(src.glob("Uniform2754PairedHighMediumStep*.lean"))

    q73 = 73
    step9_conv_calls = 0
    step9_max_prod_bits = 0
    step9_cum_prod_bytes = 0
    step9_broadmass_pows = 0
    max_claim_coeff_bits_73 = 0
    max_claim_deg_excess = 0
    for d in range(q73 + 1):
        for i_b in (False, True):
            for t in range(3):
                cp = claim_poly_1d(tf, 0, d, 0, True, i_b, t)
                max_claim_deg_excess = max(max_claim_deg_excess, (len(cp) - 1) - d)
                for c in cp:
                    max_claim_coeff_bits_73 = max(max_claim_coeff_bits_73, c.bit_length())

    for f in range(3):
        for k in range(q73 + 1):
            n = q73 - k
            step9_broadmass_pows += n + 1
            for d in range(n + 1):
                if k + d >= 7:
                    s_bits = 365 + 20 * (k + d)
                    m_len = (k + d + 1) * 6
                    prod_bits = 2 * s_bits * m_len
                    step9_conv_calls += 1
                    step9_max_prod_bits = max(step9_max_prod_bits, prod_bits)
                    step9_cum_prod_bytes += prod_bits // 8

    # Actual Tile.arrival cutoff d < 13 (10 <= d <= 12, 0 <= k <= 5 => k + d <= 17):
    max_arrival_d12_prod_bits = 0
    for k in range(6):
        for d in range(10, 13):
            s_bits = 365 + 20 * (k + d)
            m_len = (k + d + 1) * 6
            slab_bits = (d + 1) * m_len * s_bits
            fwd_bits = m_len * s_bits
            max_arrival_d12_prod_bits = max(max_arrival_d12_prod_bits, slab_bits + fwd_bits)

    base_sh, post_fxrd, base_nar, post_nar = compute_dynamic_tile_sharing_counts(tf)

    lines = [
        f"public_inventory: pairedhigh_files={len(ph_files)} pairedhigh_bytes={ph_bytes} step73_files={len(step73_files)} med50_files={len(med50_files)} tile_files={len(tile_check_files)} bundle_files={len(bundle_files)}",
        f"real_src_verification: finish_and_slab_checks={real_checks} max_deg_minus_d={max_claim_deg_excess} max_claim73_scalar_bits={max_claim_coeff_bits_73}",
        f"step9_q73_model: big_convs={step9_conv_calls}->0 max_conv_bits={step9_max_prod_bits} cum_final_product_bytes={step9_cum_prod_bytes}->0 broadmass_evals={step9_broadmass_pows}->222",
        f"tile_cutoff13_and_local_model: max_arrival_d12_bits={max_arrival_d12_prod_bits}->0 checklocal_sharing_calls={base_sh}->{post_fxrd} checklocal_narrow_calls={base_nar}->{post_nar}",
    ]
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
