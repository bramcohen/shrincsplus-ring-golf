"""Exact algebraic verification and bignum/operation census for PairedHighFast2752 (Step9, StepU64, MediumStep*, Q{30,34,44}B*)."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]


def radix_b(b):
    if b == 0:
        return 128
    if b == 1:
        return 64
    if b <= 7:
        return 128
    return 2048


def starts_ub(u, b):
    if b == 0:
        return 4
    if b == 1:
        return 3 if u == 16 else (2 if u == 32 else 1)
    return 0


def fall(n, k):
    cur = 1
    for j in range(k):
        cur = (n - j) * cur
    return cur


def slot_val(v, x_var, j):
    base = 0 if v else 32
    if j == 0:
        return base + 30 + 2 * x_var
    if j == 1:
        return base + 28 + 4 * x_var
    if j == 2:
        return base + 24 + 8 * x_var
    return base + 16 + 16 * x_var


def active_val(start, v, x_var, j):
    return 0 if j < start else slot_val(v, x_var, j)


def ask_val(start, v, x_var, s, j):
    if not s:
        return 2
    return 0 if j < start else 128 * (16 + slot_val(v, x_var, j))


def bare_charge(start, d, e, wide, v, y_var, i_b, a_b, c_b, r_b):
    h = (2 if i_b else 0) + (2 if a_b else 0)
    l = (2 if c_b else 0) + (2 if r_b else 0)
    u_val = active_val(start, v, y_var, 0) + active_val(start, v, y_var, 1)
    v_val = active_val(start, v, y_var, 2) + active_val(start, v, y_var, 3)
    fee = fall(d, l + h) if wide else fall(d - e, l) * fall(e, h)
    if fee == 0:
        return 0
    seats = (
        ask_val(start, v, y_var, i_b, 0)
        * ask_val(start, v, y_var, a_b, 1)
        * ask_val(start, v, y_var, c_b, 2)
        * ask_val(start, v, y_var, r_b, 3)
    )
    if seats == 0:
        return 0
    if wide:
        free = (u_val + v_val) ** max(0, d - (l + h))
    else:
        free = (v_val ** max(0, d - e - l)) * (u_val ** max(0, e - h))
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
                    val = (8 * zt) if tag == 0 else ((4 * (zf - zt)) if tag == 1 else 0)
                tot += val
    return tot


def bare_run(start, k, d, e, wide, y_var, i_b, tag):
    return ((15 + y_var) ** k) * bare_claim(start, d, e, wide, y_var, i_b, tag)


def full_entry_big(u, b, k, d, e, wide, i_b, x_var):
    y_var = x_var ** 6
    p0 = bare_run(starts_ub(u, b), k, d, e, wide, y_var, i_b, 0)
    p1 = bare_run(starts_ub(u, b), k, d, e, wide, y_var, i_b, 1)
    p2 = bare_run(starts_ub(u, b), k, d, e, wide, y_var, i_b, 2)
    z = p0 + (x_var ** 2) * p1 + (x_var ** 4) * p2
    return (radix_b(b) ** (k + d + 1)) * (1 + x_var) * z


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


def poly_mul_lin(p, a0, a1):
    """Multiply 1D scalar polynomial list p by (a0 + a1 * Y)."""
    n = len(p)
    out = [0] * (n + 1)
    for idx, c in enumerate(p):
        if c:
            out[idx] += a0 * c
            out[idx + 1] += a1 * c
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_pow_lin(a0, a1, exp):
    p = [1]
    for _ in range(exp):
        p = poly_mul_lin(p, a0, a1)
    return p


def poly_add(p, q):
    m = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(m)]


def poly_sub(p, q):
    m = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(m)]


def slot_lin(v, j):
    base = 0 if v else 32
    if j == 0:
        return (base + 30, 2)
    if j == 1:
        return (base + 28, 4)
    if j == 2:
        return (base + 24, 8)
    return (base + 16, 16)


def active_lin(start, v, j):
    return (0, 0) if j < start else slot_lin(v, j)


def ask_lin(start, v, s, j):
    if not s:
        return (2, 0)
    if j < start:
        return (0, 0)
    a0, a1 = slot_lin(v, j)
    return (128 * (16 + a0), 128 * a1)


def claim_poly_1d(start, d, e, wide, i_b, tag):
    """Exact 1D scalar polynomial in Y of degree <= d+4 for Bare.claim (zero megabit integers!)."""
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
                        for _ in range(max(0, d - (l + h))):
                            p = poly_mul_lin(p, u0 + v0, u1 + v1)
                    else:
                        for _ in range(max(0, d - e - l)):
                            p = poly_mul_lin(p, v0, v1)
                        for _ in range(max(0, e - h)):
                            p = poly_mul_lin(p, u0, u1)
                    return p

                if i_b or a_b or c_b or r_b:
                    if tag == 2:
                        tot = poly_add(tot, poly_add(z_poly(False), z_poly(True)))
                else:
                    if tag == 0:
                        zt = z_poly(True)
                        tot = poly_add(tot, [8 * x for x in zt])
                    elif tag == 1:
                        diff = poly_sub(z_poly(False), z_poly(True))
                        tot = poly_add(tot, [4 * x for x in diff])
    return tot


def build_h_table(g_fn, max_n):
    """Build H_t^{(k)}(m) = sum_{r=0}^k C(k,r) 15^{k-r} (g(false,t,m+r) + g(true,t,m+r)) via 15*H[m]+H[m+1]."""
    h_tab = {}
    for t in range(3):
        row = [g_fn(False, t, m) + g_fn(True, t, m) for m in range(max_n + 1)]
        rows_k = [tuple(row)]
        for _k in range(1, max_n + 1):
            row = [15 * row[m] + row[m + 1] for m in range(len(row) - 1)]
            rows_k.append(tuple(row))
        h_tab[t] = tuple(rows_k)
    return h_tab


def broad_mass_1d_coeffs(n):
    """Exact 1D polynomial coefficients of broadMass n R 0 = (1+R)^(n-min(4,n))*(1+2R)^...*(1+4R)^..."""
    p = poly_pow_lin(1, 1, n - min(4, n))
    for _ in range(min(4, n) - min(2, n)):
        p = poly_mul_lin(p, 1, 2)
    for _ in range(min(2, n)):
        p = poly_mul_lin(p, 1, 4)
    return p + [0] * (n + 1 - len(p))


def broad_mass_big(n, e_var, l_var):
    f1 = 1 + e_var + l_var
    f2 = 1 + 2 * e_var + 2 * l_var
    f4 = 1 + 4 * e_var + 4 * l_var
    return (
        (f1 ** (n - min(4, n)))
        * (f2 ** (min(4, n) - min(2, n)))
        * (f4 ** min(2, n))
    )


def verify_identities():
    # 1. Verify broadMass 1D scalar recurrence against broadMass n R 0 / R^d % R for n in {0, 3, 25, 73}.
    for n in (0, 3, 25, 73):
        r_base = 1 + broad_mass_big(n, 1, 1)
        bm_big = broad_mass_big(n, r_base, 0)
        coeffs = broad_mass_1d_coeffs(n)
        for d in range(n + 1):
            got = (bm_big // (r_base ** d)) % r_base
            assert got == coeffs[d], (n, d, got, coeffs[d])

    # 2. Verify scalar H^{(k)} + claim_poly_1d against 1.62-megabit wide=true slab * forward at k+d up to 35
    #    (and measure exact bit widths up to k+d = 73!).
    def sample_g(o_b, t, s):
        return (1 << 120) + 997 * s + 31 * t + (7 if o_b else 3)

    def flat_g(j):
        return sample_g((j % 2) == 1, (j % 6) // 2, j // 6)

    h_tab = build_h_table(sample_g, 40)
    for u, b, k, d, i_b in ((16, 9, 4, 5, False), (16, 1, 10, 12, True), (64, 1, 15, 20, False)):
        s_bits = 365 + 20 * (k + d)
        m_len = (k + d + 1) * 6
        slab_val = full_entry_big(u, b, k, d, 0, True, i_b, 1 << s_bits)
        fwd_val = forward_pack(s_bits, flat_g, m_len)
        prod_big = slab_val * fwd_val
        exp_slot = (prod_big >> (s_bits * (m_len - 1))) & ((1 << s_bits) - 1)

        start = starts_ub(u, b)
        rad_pow = radix_b(b) ** (k + d + 1)
        fast_dot = 0
        for t in range(3):
            cp = claim_poly_1d(start, d, 0, True, i_b, t)
            hk = h_tab[t][k]
            fast_dot += sum(c * hk[m] for m, c in enumerate(cp) if m < len(hk))
        fast_dot *= rad_pow
        assert fast_dot == exp_slot, (u, b, k, d, i_b)

    # 3. Verify wide=false arrival slab * forward across all e in 0..d (up to multi-megabit slab!).
    for u, b, k, d, i_b in ((16, 10, 5, 12, False), (32, 1, 3, 14, True)):
        s_bits = 365 + 20 * (k + d)
        m_len = (k + d + 1) * 6
        slab_val = backward_pack(
            s_bits * m_len,
            lambda e: full_entry_big(u, b, k, d, e, False, i_b, 1 << s_bits),
            d + 1,
        )
        fwd_val = forward_pack(s_bits, flat_g, m_len)
        prod_big = slab_val * fwd_val
        start = starts_ub(u, b)
        rad_pow = radix_b(b) ** (k + d + 1)
        for e in range(d + 1):
            exp_e = (prod_big >> (s_bits * (m_len * e + (m_len - 1)))) & ((1 << s_bits) - 1)
            fast_e = 0
            for t in range(3):
                cp = claim_poly_1d(start, d, e, False, i_b, t)
                hk = h_tab[t][k]
                fast_e += sum(c * hk[m] for m, c in enumerate(cp) if m < len(hk))
            fast_e *= rad_pow
            assert fast_e == exp_e, (u, b, k, d, e, i_b)


def main():
    verify_identities()
    src = ROOT / "src"

    # Inventory public PairedHigh Step / MediumStep / Tile modules.
    step73_files = sorted(src.glob("Uniform2754PairedHighStep*.lean")) + sorted(
        src.glob("Uniform2754PairedHighS10K*.lean")
    )
    med50_files = sorted(src.glob("Uniform2754PairedHighMediumStep*.lean"))

    # Exact bignum & operation profile of one q = 73 stage (Uniform2754PairedHighStep9 / StepU64):
    q73 = 73
    step9_conv_calls = 0
    step9_max_prod_bits = 0
    step9_cum_prod_bytes = 0
    step9_broadmass_pows = 0
    max_claim_coeff_bits_73 = 0
    for d in range(q73 + 1):
        for i_b in (False, True):
            for t in range(3):
                cp = claim_poly_1d(0, d, 0, True, i_b, t)
                for c in cp:
                    max_claim_coeff_bits_73 = max(max_claim_coeff_bits_73, abs(c).bit_length())

    for f in range(3):
        for k in range(q73 + 1):
            n = q73 - k
            step9_broadmass_pows += n + 1  # broadMass n R 0 re-evaluated inside fun d => ...
            for d in range(n + 1):
                if k + d >= 7:
                    s_bits = 365 + 20 * (k + d)
                    m_len = (k + d + 1) * 6
                    prod_bits = 2 * s_bits * m_len
                    step9_conv_calls += 1
                    step9_max_prod_bits = max(step9_max_prod_bits, prod_bits)
                    step9_cum_prod_bytes += prod_bits // 8

    # Tile arrival (wide = false) max bignum size at q = 44 (e.g. Q44B10K0: k=0, d=43) & checkLocal sharing calls:
    q44_max_arrival_bits = 0
    for d in range(10, 44):
        s_bits = 365 + 20 * d
        m_len = (d + 1) * 6
        slab_bits = (d + 1) * m_len * s_bits
        fwd_bits = m_len * s_bits
        q44_max_arrival_bits = max(q44_max_arrival_bits, slab_bits + fwd_bits)

    # In checkLocal (b >= 3): x in 0..8, f in 0..2, y in 0..8, z in 0..8 (2,187 cells per k):
    # Each cell calls L d e for 0 <= e <= d < 10 (55 sharing calls -> 10 distinct d slab*forward calls),
    # whereas clipped n d y in 0..4 depends only on size(y) in {0,1,2,3,4} and is independent of z in 0..8!
    size_of_y = (0, 1, 1, 2, 2, 2, 3, 3, 4)  # 5 distinct sizes across y = 0..8
    base_local_d_evals_per_k = 9 * 3 * 9 * 9 * 10
    post_local_d_evals_per_k = 9 * 3 * len(set(size_of_y)) * 10

    lines = [
        f"step_inventory: step73_public_files={len(step73_files)} med50_public_files={len(med50_files)}",
        f"step9_q73_profile: big_convs={step9_conv_calls}->0 max_conv_bits={step9_max_prod_bits} cum_conv_product_bytes={step9_cum_prod_bytes}->0 broadmass_big_evals={step9_broadmass_pows}->74 max_claim73_scalar_bits={max_claim_coeff_bits_73}",
        f"tile_q44_profile: max_arrival_conv_bits={q44_max_arrival_bits}->0 local_d_slab_evals_per_k={base_local_d_evals_per_k}->{post_local_d_evals_per_k}",
    ]
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
