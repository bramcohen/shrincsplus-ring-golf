#!/usr/bin/env python3
"""Verify RankCertFast2752 (C8): unpacked 45-monomial + (w <= 4, jb < 12) rank-slice engine.

Measures the exact RankCertK* public inventory on origin/main (145 RankCertK* files = 518,158 B,
including 119 RankCertK_* slice/checkpoint files = 367,140 B, 270 eval% calls, 932 decide +kernel
declarations, plus orphan RankCert_0_0 = 24,573 B) and verifies all 21 full slices
((0, 0) and sh in {1, 2, 4, 5}, m in 0..4; 273 group checks across all 234 active sharedEBank
groups / 5,138 CompactEdges) using a single per-shape pass over 45-slot (a + b <= 8) integer
arrays with w-separated mask sums (< 128-bit words) and 12-bin hat convolution (< 148-bit words).
"""

from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[3]
SRC = ROOT / "src"


def measure_inventory():
    k_files = sorted(SRC.glob("Uniform2752FinalPProductRankCertK*.lean"))
    ku_files = [p for p in k_files if "RankCertK_" in p.name]
    k_bytes = sum(p.stat().st_size for p in k_files)
    ku_bytes = sum(p.stat().st_size for p in ku_files)
    eval_cnt = 0
    dk_cnt = 0
    for p in k_files:
        txt = p.read_text()
        eval_cnt += txt.count("eval%")
        dk_cnt += txt.count("decide +kernel")
    orphan = SRC / "Uniform2752FinalPProductRankCert_0_0.lean"
    orphan_bytes = orphan.stat().st_size if orphan.exists() else 0
    assert len(k_files) == 145, len(k_files)
    assert k_bytes == 518_158, k_bytes
    assert len(ku_files) == 119, len(ku_files)
    assert ku_bytes == 367_140, ku_bytes
    assert eval_cnt == 270, eval_cnt
    assert dk_cnt == 932, dk_cnt
    return len(k_files), k_bytes, len(ku_files), ku_bytes, eval_cnt, dk_cnt, orphan_bytes


def parse_alphabet():
    txt = (SRC / "Alias29Alphabet.lean").read_text()
    return {
        k: int(re.search(rf"def {k} : Nat := (0x[0-9a-fA-F]+)", txt).group(1), 16)
        for k in ("top", "second", "middle", "last")
    }


def parse_ebank():
    txt = (SRC / "Uniform2752FinalPProductEBankDefs.lean").read_text()
    ebank = {}
    mask60 = 0xFFFFFFFFFFFFFFF
    for m_arm in re.finditer(r"\|\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\s*=>\s*\[(.*?)\]", txt, re.S):
        sh, role, k, m_val = (int(m_arm.group(i)) for i in range(1, 5))
        packs = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", m_arm.group(5))]
        edges = []
        for pack in packs:
            a = pack & 15
            b = (pack >> 4) & 15
            mask = (pack >> 8) & 0x1FFFFF
            rest = pack >> 29
            flat_w = (rest & mask60) if (mask & 1) else 0
            if mask & 1:
                rest >>= 60
            m2 = mask >> 1
            shifts = {}
            tot = flat_w
            for s_idx in range(20):
                if m2 & 1:
                    w = rest & mask60
                    rest >>= 60
                    tot += w
                    shifts[s_idx] = shifts.get(s_idx, 0) + w
                m2 >>= 1
            edges.append((a, b, tot, flat_w, shifts))
        ebank[(sh, role, k, m_val)] = edges
    assert len(ebank) == 234, len(ebank)
    assert sum(len(v) for v in ebank.values()) == 5_138
    return ebank


def bin_mass(r, f, i):
    if i == 0:
        return max(0, 2 * f * 2048 - r * 2048)
    return min(
        max(0, 2 * f * 2048 - (r * 2048) // (1 << i)),
        max(0, (r * 4096) // (1 << i) - f * 2048),
    )


def verify_all_slices():
    words_hex = parse_alphabet()
    ebank = parse_ebank()

    ab_pairs = []
    ab_idx = {}
    for deg in range(9):
        for a in range(deg + 1):
            b = deg - a
            ab_idx[(a, b)] = len(ab_pairs)
            ab_pairs.append((a, b))
    assert len(ab_pairs) == 45
    deg_size = [(d + 1) * (d + 2) // 2 for d in range(9)]
    shift_01 = [ab_idx[(a, b + 1)] if a + b < 8 else -1 for (a, b) in ab_pairs]
    shift_10 = [ab_idx[(a + 1, b)] if a + b < 8 else -1 for (a, b) in ab_pairs]

    def mul_tri_1d(p, deg, c10, c01, c00):
        sz_in = deg_size[deg]
        sz_out = deg_size[deg + 1]
        out = [0] * sz_out
        if c00:
            for i in range(sz_in):
                v = p[i]
                if v:
                    out[i] += v * c00
        if c01:
            for i in range(sz_in):
                v = p[i]
                if v:
                    out[shift_01[i]] += v * c01
        if c10:
            for i in range(sz_in):
                v = p[i]
                if v:
                    out[shift_10[i]] += v * c10
        return out

    def mul_tri_z(pz, deg, w_max, t0, tz):
        c10, c01, c00 = t0
        z10, z01 = tz
        sz_in = deg_size[deg]
        sz_out = deg_size[deg + 1]
        out = [[0] * sz_out for _ in range(w_max + 2)]
        for w in range(w_max + 1):
            pw = pz[w]
            ow = out[w]
            if c00:
                for i in range(sz_in):
                    v = pw[i]
                    if v:
                        ow[i] += v * c00
            if c01:
                for i in range(sz_in):
                    v = pw[i]
                    if v:
                        ow[shift_01[i]] += v * c01
            if c10:
                for i in range(sz_in):
                    v = pw[i]
                    if v:
                        ow[shift_10[i]] += v * c10
            if z01 or z10:
                ow1 = out[w + 1]
                if z01:
                    for i in range(sz_in):
                        v = pw[i]
                        if v:
                            ow1[shift_01[i]] += v * z01
                if z10:
                    for i in range(sz_in):
                        v = pw[i]
                        if v:
                            ow1[shift_10[i]] += v * z10
        return out

    shapes = {
        0: ("top", 255, 7, 4, [0]),
        1: ("second", 255, 6, 3, [0, 1, 2, 3, 4]),
        2: ("second", 255, 6, 2, [0, 1, 2, 3, 4]),
        4: ("middle", 1445, 8, 0, [0, 1, 2, 3, 4]),
        5: ("last", 2025, 7, 0, [0, 1, 2, 3, 4]),
    }
    masks_pos = [0, 2, 4, 6, 8, 10, 12, 14]
    role_rates = {1: (2, 1, 1, 1), 2: (4, 2, 1, 1), 3: (0, 4, 2, 1), 4: (0, 0, 4, 2), 5: (0, 0, 0, 4)}

    def mask_sign(m_bits):
        return 1 if m_bits in (0, 6, 10, 12) else -1

    def sigma_split(sh_v, i_rem):
        if sh_v == 0:
            if i_rem == 1:
                return ([(-4, 1)], 1)
            if i_rem >= 3:
                s = -1 if i_rem <= 4 else -2
                pw = 4 if i_rem <= 4 else 8
                return ([(s, 2 * i_rem - pw), (s + 1, pw - i_rem)], i_rem)
            return ([(0, 1)], 1)
        return ([(0, 1)], 1)

    max_w_bits = 0
    max_acc_bits = 0
    total_corners = 0
    slices_checked = 0
    group_checks = 0
    fails = 0

    for sh, (wname, n_rad, cap, st, m_list) in shapes.items():
        l_dim = cap + 2
        t_top = cap + 1
        cnt = [[[[0] * l_dim for _ in range(l_dim)] for _ in range(l_dim)] for _ in range(l_dim)]
        v = words_hex[wname]
        for _ in range(n_rad):
            w = v & 0xFFFF
            v >>= 16
            cnt[(w & 15) + 1][((w >> 4) & 15) + 1][((w >> 8) & 15) + 1][((w >> 12) & 15) + 1] += 1
        for a in range(1, l_dim):
            for b in range(l_dim):
                for c in range(l_dim):
                    for d in range(l_dim):
                        cnt[a][b][c][d] += cnt[a - 1][b][c][d]
        for a in range(l_dim):
            for b in range(1, l_dim):
                for c in range(l_dim):
                    for d in range(l_dim):
                        cnt[a][b][c][d] += cnt[a][b - 1][c][d]
        for a in range(l_dim):
            for b in range(l_dim):
                for c in range(1, l_dim):
                    for d in range(l_dim):
                        cnt[a][b][c][d] += cnt[a][b][c - 1][d]
        for a in range(l_dim):
            for b in range(l_dim):
                for c in range(l_dim):
                    for d in range(1, l_dim):
                        cnt[a][b][c][d] += cnt[a][b][c][d - 1]

        hat12 = [[bin_mass(n_rad, f, jb) for jb in range(12)] for f in range(n_rad + 1)]
        g = [
            [
                [
                    [[2048 * cnt[x0][x1][x2][x3], *hat12[cnt[x0][x1][x2][x3]]] for x3 in range(l_dim)]
                    for x2 in range(l_dim)
                ]
                for x1 in range(l_dim)
            ]
            for x0 in range(l_dim)
        ]
        for axis in range(4):
            ng = [[[[[0] * 13 for _ in range(l_dim)] for _ in range(l_dim)] for _ in range(l_dim)] for _ in range(l_dim)]
            for x0 in range(l_dim):
                for x1 in range(l_dim):
                    for x2 in range(l_dim):
                        for x3 in range(l_dim):
                            v0 = g[x0][x1][x2][x3]
                            nx = [x0, x1, x2, x3]
                            nx[axis] += 1
                            if nx[axis] < l_dim:
                                v1 = g[nx[0]][nx[1]][nx[2]][nx[3]]
                                ng[x0][x1][x2][x3] = [v0[q] - v1[q] for q in range(13)]
                            else:
                                ng[x0][x1][x2][x3] = list(v0)
            g = ng

        corners = []
        for x0 in range(l_dim):
            for x1 in range(l_dim):
                for x2 in range(l_dim):
                    for x3 in range(l_dim):
                        vec = g[x0][x1][x2][x3]
                        cs = vec[0]
                        cf12 = vec[1:]
                        if cs == 0 and all(x == 0 for x in cf12):
                            continue
                        corners.append((
                            x0 == t_top, x1 == t_top, x2 == t_top, x3 == t_top,
                            cs, cf12,
                            cnt[x0][t_top][t_top][t_top], cnt[x0][x1][t_top][t_top],
                            cnt[x0][x1][x2][t_top], cnt[x0][x1][x2][x3],
                            cnt[t_top][x1][t_top][t_top], cnt[t_top][x1][x2][t_top],
                            cnt[t_top][x1][x2][x3], cnt[t_top][t_top][x2][t_top],
                            cnt[t_top][t_top][x2][x3], cnt[t_top][t_top][t_top][x3],
                        ))
        total_corners += len(corners)

        tot_acc = {}
        shf_acc = {}
        for m in m_list:
            nb = 5 if (sh >= 4 and m >= 1) else 1
            k_hi = 8 - m
            tot_acc[m] = [[[0] * 45 for _ in range(k_hi + 1)] for _ in range(nb)]
            shf_acc[m] = [[[[0] * 16 for _ in range(45)] for _ in range(k_hi + 1)] for _ in range(nb)]

        def slot_polys_split(pt, mask, z_on):
            f0, f1, f2, f3, _, _, c01, c02, c03, c04, c12, c13, c14, c23, c24, c34 = pt
            c10 = (
                (4 * c01 if (f1 and (mask & 2) == 0) else 0)
                + (2 * c02 if (f2 and (mask & 6) == 0) else 0)
                + (c03 if (f3 and (mask & 14) == 0) else 0)
            )
            cc01 = 8 * n_rad if f0 else 0
            c00 = c04 if (mask & 14) == 0 else 0
            c_tri = (c10, cc01, c00)
            if st <= 0:
                s0_0 = (
                    (4 * n_rad if (f1 and (mask & 2) == 0) else 0)
                    + (2 * c12 if (f2 and (mask & 6) == 0) else 0)
                    + (c13 if (f3 and (mask & 14) == 0) else 0),
                    (8 * n_rad if f0 else 0) + (8 * c01 if not z_on else 0),
                    c14 if (mask & 14) == 0 else 0,
                )
                s0_z = (0, 8 * c01) if z_on else (0, 0)
            else:
                s0_0, s0_z = (0, 0, 0), (0, 0)
            if st <= 1:
                s1_0 = (
                    (8 * n_rad if f1 else 0)
                    + (4 * n_rad if (f2 and (mask & 4) == 0) else 0)
                    + (2 * c23 if (f3 and (mask & 12) == 0) else 0),
                    0 if z_on else 8 * c12,
                    2 * c24 if (mask & 12) == 0 else 0,
                )
                s1_z = (0, 8 * c12) if z_on else (0, 0)
            else:
                s1_0, s1_z = (0, 0, 0), (0, 0)
            if st <= 2:
                s2_0 = (
                    (8 * n_rad if f2 else 0)
                    + (4 * n_rad if (f3 and (mask & 8) == 0) else 0)
                    + (0 if z_on else 8 * c23),
                    0,
                    4 * c34 if (mask & 8) == 0 else 0,
                )
                s2_z = (8 * c23, 0) if z_on else (0, 0)
            else:
                s2_0, s2_z = (0, 0, 0), (0, 0)
            if st <= 3:
                s3_0 = ((8 * n_rad if f3 else 0) + (0 if z_on else 8 * c34), 0, 8 * n_rad)
                s3_z = (8 * c34, 0) if z_on else (0, 0)
            else:
                s3_0, s3_z = (0, 0, 0), (0, 0)
            f_0 = (
                s0_0[0] + s1_0[0] + s2_0[0] + s3_0[0],
                s0_0[1] + s1_0[1] + s2_0[1] + s3_0[1],
                s0_0[2] + s1_0[2] + s2_0[2] + s3_0[2],
            )
            f_z = (s0_z[0] + s1_z[0] + s2_z[0] + s3_z[0], s0_z[1] + s1_z[1] + s2_z[1] + s3_z[1])
            return c_tri, (f_0, f_z), [(s0_0, s0_z), (s1_0, s1_z), (s2_0, s2_z), (s3_0, s3_z)]

        for pt in corners:
            cs = pt[4]
            cf12 = pt[5]
            nz_cf = [(jb, v) for jb, v in enumerate(cf12) if v != 0]

            if cs != 0:
                c1, (f1, _), sl1_list = slot_polys_split(pt, 0, False)
                p = [1]
                ta0 = tot_acc[0][0]
                for k in range(9):
                    row = ta0[k]
                    for i, val in enumerate(p):
                        if val:
                            row[i] += cs * val
                    if k < 8:
                        p = mul_tri_1d(p, k, *c1)
                if len(m_list) > 1:
                    if sh < 4:
                        pm = [1]
                        for m in (1, 2, 3, 4):
                            pm = mul_tri_1d(pm, m - 1, *f1)
                            pk = pm
                            tam = tot_acc[m][0]
                            k_hi = 8 - m
                            for k in range(k_hi + 1):
                                row = tam[k]
                                for i, val in enumerate(pk):
                                    if val:
                                        row[i] += cs * val
                                if k < k_hi:
                                    pk = mul_tri_1d(pk, m + k, *c1)
                    else:
                        ent = [1]
                        for m in (1, 2, 3, 4):
                            if m > 1:
                                ent = mul_tri_1d(ent, m - 2, *f1)
                            bases = [mul_tri_1d(ent, m - 1, *f1)] + [
                                mul_tri_1d(ent, m - 1, *sl[0]) for sl in sl1_list
                            ]
                            k_hi = 8 - m
                            for b_idx in range(5):
                                pk = bases[b_idx]
                                tamb = tot_acc[m][b_idx]
                                for k in range(k_hi + 1):
                                    row = tamb[k]
                                    for i, val in enumerate(pk):
                                        if val:
                                            row[i] += cs * val
                                    if k < k_hi:
                                        pk = mul_tri_1d(pk, m + k, *c1)

            if nz_cf:
                cu0, _, _ = slot_polys_split(pt, 0, True)
                p = [1]
                sa0 = shf_acc[0][0]
                for k in range(9):
                    if k >= 1:
                        row = sa0[k]
                        sz_act = deg_size[k - 1]
                        for i in range(sz_act):
                            val = p[i]
                            if val:
                                bl = abs(val).bit_length()
                                if bl > max_w_bits:
                                    max_w_bits = bl
                                cell = row[i]
                                for jb, cfv in nz_cf:
                                    cell[jb] += val * cfv
                    if k < 8:
                        p = mul_tri_1d(p, k, *cu0)

                if len(m_list) > 1:
                    groups = []
                    for mask in masks_pos:
                        sgn = mask_sign(mask)
                        d = slot_polys_split(pt, mask, True)
                        for idx_g, (w_g, d_g) in enumerate(groups):
                            if d_g == d:
                                groups[idx_g] = (w_g + sgn, d_g)
                                break
                        else:
                            groups.append((sgn, d))
                    groups = [(w_g, d_g) for (w_g, d_g) in groups if w_g != 0]

                    if groups:
                        nb = 5 if sh >= 4 else 1
                        loc = {
                            m: [
                                [[[0] * deg_size[m + k] for _ in range(m + 1)] for k in range(8 - m + 1)]
                                for _ in range(nb)
                            ]
                            for m in (1, 2, 3, 4)
                        }
                        for w_g, (cu, fu, slu) in groups:
                            if sh < 4:
                                pm = [[1]]
                                for m in (1, 2, 3, 4):
                                    pm = mul_tri_z(pm, m - 1, m - 1, fu[0], fu[1])
                                    pk = pm
                                    k_hi = 8 - m
                                    loc_m = loc[m][0]
                                    for k in range(k_hi + 1):
                                        if k >= 1:
                                            dst_k = loc_m[k]
                                            for w in range(m + 1):
                                                pkw = pk[w]
                                                dst_kw = dst_k[w]
                                                for i, val in enumerate(pkw):
                                                    if val:
                                                        dst_kw[i] += w_g * val
                                        if k < k_hi:
                                            pk = [mul_tri_1d(pk[w], m + k, *cu) for w in range(m + 1)]
                            else:
                                ent = [[1]]
                                for m in (1, 2, 3, 4):
                                    if m > 1:
                                        ent = mul_tri_z(ent, m - 2, m - 2, fu[0], fu[1])
                                    bases = [mul_tri_z(ent, m - 1, m - 1, fu[0], fu[1])] + [
                                        mul_tri_z(ent, m - 1, m - 1, sl[0], sl[1]) for sl in slu
                                    ]
                                    k_hi = 8 - m
                                    for b_idx in range(5):
                                        pk = bases[b_idx]
                                        loc_mb = loc[m][b_idx]
                                        for k in range(k_hi + 1):
                                            if k >= 1:
                                                dst_k = loc_mb[k]
                                                for w in range(m + 1):
                                                    pkw = pk[w]
                                                    dst_kw = dst_k[w]
                                                    for i, val in enumerate(pkw):
                                                        if val:
                                                            dst_kw[i] += w_g * val
                                            if k < k_hi:
                                                pk = [mul_tri_1d(pk[w], m + k, *cu) for w in range(m + 1)]

                        for m in (1, 2, 3, 4):
                            k_hi = 8 - m
                            for b_idx in range(nb):
                                samb = shf_acc[m][b_idx]
                                loc_mb = loc[m][b_idx]
                                for k in range(1, k_hi + 1):
                                    dst_row = samb[k]
                                    src_k = loc_mb[k]
                                    sz_act = deg_size[m + k - 1]
                                    for w in range(m + 1):
                                        src_kw = src_k[w]
                                        for i in range(sz_act):
                                            val = src_kw[i]
                                            if val:
                                                bl = abs(val).bit_length()
                                                if bl > max_w_bits:
                                                    max_w_bits = bl
                                                cell = dst_row[i]
                                                for jb, cfv in nz_cf:
                                                    cell[w + jb] += val * cfv

        for m in m_list:
            slices_checked += 1
            k_hi = 8 - m
            out_roles = [0] if (sh < 4 or m == 0) else [0, 1, 2]
            for k in range(k_hi + 1):
                den = 2048 * n_rad * ((16 * n_rad) ** k) * ((32768 * n_rad) ** m)
                for out_r in out_roles:
                    group_checks += 1
                    es = ebank.get((sh, out_r, k, m), [])
                    seen = set()
                    for e in es:
                        assert (e[0], e[1]) not in seen
                        seen.add((e[0], e[1]))
                        assert all(s_idx < 20 for s_idx in e[4])
                    edge_map = {(e[0], e[1]): e for e in es}

                    def build_prefs(rr):
                        nonlocal max_acc_bits
                        if rr == 0:
                            t_vec = tot_acc[m][0][k]
                            s_vec = shf_acc[m][0][k]
                        else:
                            ws = role_rates[rr]
                            t_vec = [sum(ws[bi] * tot_acc[m][bi + 1][k][i] for bi in range(4)) for i in range(45)]
                            s_vec = [
                                [sum(ws[bi] * shf_acc[m][bi + 1][k][i][beta] for bi in range(4)) for beta in range(16)]
                                for i in range(45)
                            ]
                        rows = {}
                        for i, (a, b) in enumerate(ab_pairs):
                            tv = t_vec[i]
                            sv = s_vec[i]
                            if tv:
                                bl = abs(tv).bit_length()
                                if bl > max_acc_bits:
                                    max_acc_bits = bl
                            for bv in sv:
                                if bv:
                                    bl = abs(bv).bit_length()
                                    if bl > max_acc_bits:
                                        max_acc_bits = bl
                            if tv < 0:
                                return None
                            if tv == 0:
                                if k > 0 and (a + b < k + m) and any(bv != 0 for bv in sv):
                                    return None
                                continue
                            bins = sv if (k > 0 and a + b < k + m) else [0] * 16
                            if any(bv < 0 for bv in bins):
                                return None
                            sb = sum(bins)
                            if tv < sb:
                                return None
                            flat = tv - sb
                            pref = [flat]
                            cur = flat
                            for bv in bins:
                                cur += bv
                                pref.append(cur)
                            rows[(a, b)] = pref
                        return rows

                    if out_r == 0:
                        rows = build_prefs(0)
                    elif out_r == 1:
                        rows = build_prefs(1)
                    else:
                        r_list = [build_prefs(rr) for rr in (2, 3, 4, 5)]
                        if any(r is None for r in r_list):
                            rows = None
                        else:
                            all_keys = sorted(set().union(*(r.keys() for r in r_list)))
                            rows = {
                                ab: [max((r[ab][idx] if ab in r else 0) for r in r_list) for idx in range(17)]
                                for ab in all_keys
                            }

                    if rows is None:
                        fails += 1
                        continue
                    for (a, b), pref in rows.items():
                        if a + b > k + m or (a, b) not in edge_map:
                            fails += 1
                            break
                        e = edge_map[(a, b)]
                        i_rem = k + m - a - b
                        sp_list, sp_den = sigma_split(sh, i_rem)
                        cp = 0
                        ep = 0
                        for idx in range(21):
                            if idx == 0:
                                sw_val = pref[0] * sp_den
                                ew_val = e[3]
                            else:
                                sw_val = 0
                                for beta in range(16):
                                    d = pref[beta + 1] - pref[beta]
                                    if d:
                                        for s_off, s_w in sp_list:
                                            if s_w:
                                                pos = 5 + beta - m + s_off
                                                assert 1 <= pos <= 20
                                                if pos == idx:
                                                    sw_val += s_w * d
                                ew_val = e[4].get(idx - 1, 0)
                            cp += sw_val
                            ep += ew_val
                            if (cp << 60) > den * sp_den * ep:
                                fails += 1
                                break

    assert slices_checked == 21
    assert fails == 0
    return total_corners, slices_checked, group_checks, max_w_bits, max_acc_bits, fails


def main():
    kf, kb, kuf, kub, ev, dk, ob = measure_inventory()
    print(
        f"INVENTORY rankcert_k_files={kf} rankcert_k_bytes={kb} slice_files={kuf} "
        f"slice_bytes={kub} eval_pct={ev} decide_kernel={dk} orphan_0_0_bytes={ob}"
    )
    corners, slices, groups, w_bits, acc_bits, fails = verify_all_slices()
    print(
        f"RANKCERT_FAST shapes=5 slices={slices} corners={corners} group_checks={groups} "
        f"max_w_bits={w_bits} max_acc_bits={acc_bits} fails={fails}"
    )


if __name__ == "__main__":
    main()
