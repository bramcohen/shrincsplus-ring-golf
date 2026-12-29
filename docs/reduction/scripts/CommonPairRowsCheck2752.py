#!/usr/bin/env python3
"""Independent exact rational falsification check for CommonPairRows at 2,752.

Evaluates both sides of
    def CommonPairRows : Prop :=
      forall t : Fin 28, 3 <= t.val + 1 -> commonPairRow t <= pairCap t
from src/Uniform2752RetainAssembly.lean and src/Uniform2752RetainLateRates.lean
(a worker branch, 2857140cf526ab23b8ebf166a8e116cdaffe38c2) over Q (using
fractions.Fraction and exact integer arithmetic) directly from the Lean source
files under src/.

Usage:
    python3 -I -B docs/reduction/scripts/CommonPairRowsCheck2752.py [t_min [t_max]]
Defaults to the full range t = 2..27 (loads q = t + 1 = 3..28).
"""

from fractions import Fraction
import math
from pathlib import Path
import re
import sys
import time

REPO = Path(__file__).resolve().parents[3]

UNIT_BITS = 500
UNIT_500 = 1 << UNIT_BITS
PRECISION_BITS = 32

# pairTicks : Vector Nat 28 from src/Uniform2752RetainAssembly.lean
# (a worker branch, 2857140cf526ab23b8ebf166a8e116cdaffe38c2),
# with pairCap t := (pairTicks[t] : Q) / 10^6.
PAIR_TICKS = [
    0, 0, 3, 109, 1578, 12903, 71114,
    291440, 946153, 2498303, 5658299, 11349173, 19927491, 32503332,
    46030442, 58519961, 68676181, 79398964, 84768161, 89528251, 89596323,
    87257178, 75469872, 67723844, 62141866, 47309931, 50051291, 36841554,
]


def natsub(a: int, b: int) -> int:
    return a - b if a > b else 0


def ceil_div(num: int, den: int) -> int:
    return 0 if num <= 0 else (num + den - 1) // den


def ceil_frac(x: Fraction) -> int:
    return 0 if x <= 0 else (x.numerator + x.denominator - 1) // x.denominator


def fmt_dec(fr: Fraction, places: int = 6) -> str:
    neg = fr < 0
    fr = abs(fr)
    scale = 10 ** places
    scaled = ((fr.numerator * scale * 2) // fr.denominator + 1) // 2
    ip, fp = divmod(scaled, scale)
    s = f"{ip}.{fp:0{places}d}"
    return ("-" + s) if neg else s


def load_outer_constants():
    """Unfolds commonPrice (src/Alias29Pooled.lean) and unitCap
    (src/Uniform2752RetainLateRates.lean, src/Windows93.lean, src/Short2755.lean).
    """
    pooled_text = (REPO / "src/Alias29Pooled.lean").read_text()
    banks = {}
    for k in (0, 1, 2):
        m = re.search(rf"if k = {k} then \[([0-9,\s]+)\]", pooled_text)
        assert m, f"Missing bank for k={k}"
        banks[k] = [int(x.strip()) for x in m.group(1).split(",")]
        assert len(banks[k]) == 99

    n_vec = [512, 992, 512, 412]
    deep = [512, 960, 512, 312]
    npos = [
        (1 << 18) * (deep[1] * deep[3]),
        (1 << 18) * (deep[1] * (n_vec[3] - deep[3]) + (n_vec[1] - deep[1]) * deep[3]),
        (1 << 18) * ((n_vec[1] - deep[1]) * (n_vec[3] - deep[3])),
    ]
    o1, o3, raw_bits, w2_bits, k_msg = 39, 135, 81, 62, 4002
    base = o1 * o3 * (255 ** 3)
    q2 = (1 << w2_bits) // (255 ** 6)
    acc = Fraction((1 << raw_bits) * base * (255 ** 12) * (q2 * k_msg), 1 << 256)
    scale = acc * (1 << 127)
    z1 = 5 * deep[1] + 6 * (n_vec[1] - deep[1])
    z3 = 5 * deep[3] + 6 * (n_vec[3] - deep[3])
    z_tot = (1 << 18) * z1 * z3
    z_mod = z_tot - (36 * 614407 + 512 * 36 * 82 + 512 * z1 * 6 * 2)
    slots = [Fraction(745, 29), Fraction(820, 29), Fraction(828, 29)]
    unit_cap = [scale * (slots[k] / z_mod) for k in range(3)]

    def common_price(k: int, t: int) -> Fraction:
        return Fraction(npos[k] * banks[k][t + 1], 1 << 200)

    return common_price, unit_cap


def compute_price_nums_scaled28():
    """Computes RimArithmetic.price(c, i) * (1020 * 32400^2)^29 as exact integers
    for c in 0..5, c + i <= 28 purely from src/Uniform2754RimArithmetic*.lean.

    Note: RimArithmetic.numerator(c, h) at degree 78 carries a common factor
    (1020 * 32400^2)^(78 - 28) = (1020 * 32400^2)^50 for all c + h <= 28, while
    RimArithmetic.denominator(0) = (1020 * 32400^2)^79, leaving exact reduced
    scale DEN0_28 = (1020 * 32400^2)^29.
    """
    t0 = time.time()
    n_deg = 28
    guard_text = (REPO / "src/Uniform2754RimArithmeticGuard.lean").read_text()
    guard_ranks = [
        (int(i), int(j), int(w), 22 - (int(i) + int(j)))
        for i, j, w in re.findall(r"⟨(\d+),(\d+),(\d+)⟩", guard_text)
    ]
    assert len(guard_ranks) == 122

    def positions(cut):
        c1, c2 = cut
        res = []
        for u in (0, 1):
            lst = [(1025, 1026 - 2 * u)]
            if c1 == 0:
                lst.append(((2048 + u) % 2049, (2049 - u) % 2049))
            if c2 == 0:
                lst.append(((2050 + u) % 2049, (2051 - u) % 2049))
            if c1 < 2:
                lst.append((1024, 1025 - 2 * u))
            if c2 < 2:
                lst.append((1026, 1027 - 2 * u))
            res.append(lst)
        return res

    def hits_mask(g, q, a_bit, b_bit, v, p):
        gi, gj, _, gk = g
        qi, qj, _, qk = q
        p1, p2 = p
        leaf = (2 * p1 + v) % 2049
        sib = (2 * p1 + 1 - v) % 2049
        r_hit = (p1 == 1 - a_bit) or (p2 == 1 - a_bit and qi >= gi)
        b0 = (leaf == 2 * a_bit + 1 - b_bit) or (sib == 2 * a_bit + 1 - b_bit and qj >= gj)
        b1 = (leaf == 2 * a_bit + b_bit and qk >= gk) or (sib == 2 * a_bit + b_bit and qj == 13 and gk == 0)
        b2 = r_hit or ((2 * (1 - a_bit) + 4098 - 2 * p1) % 2049 <= 1)
        b3 = r_hit or ((2 * (1 - a_bit) + 4099 - 2 * p1) % 2049 <= 1)
        return (1 if b0 else 0) | (2 if b1 else 0) | (4 if b2 else 0) | (8 if b3 else 0)

    center_ps = [[(0, 1)], [(1, 0)]]
    avoid_center = {}
    for g_idx, g in enumerate(guard_ranks):
        for a_bit in (0, 1):
            for b_bit in (0, 1):
                by_hm = [0] * 16
                for q in guard_ranks:
                    qw = q[2]
                    for u in (0, 1):
                        for v in (0, 1):
                            for p in center_ps[u]:
                                by_hm[hits_mask(g, q, a_bit, b_bit, v, p)] += qw
                avoid_center[(g_idx, a_bit, b_bit)] = [
                    sum(by_hm[hm] for hm in range(16) if (hm & mask) == 0)
                    for mask in range(16)
                ]

    parity = [(-1) ** (bin(m).count("1")) for m in range(16)]
    pow1020 = [1020 ** k for k in range(n_deg + 1)]
    pow32400 = [32400 ** k for k in range(n_deg + 1)]
    comb = [[math.comb(n, k) for k in range(n + 1)] for n in range(n_deg + 1)]

    guards_cache = {}
    def get_guards_table(cut):
        canon_cut = (min(cut[0], cut[1]), max(cut[0], cut[1]))
        if canon_cut in guards_cache:
            return guards_cache[canon_cut]
        ps = positions(canon_cut)
        pair_weights = {}
        for g_idx, g in enumerate(guard_ranks):
            gw = g[2]
            for a_bit in (0, 1):
                for b_bit in (0, 1):
                    by_hm = [0] * 16
                    for q in guard_ranks:
                        qw = q[2]
                        for u in (0, 1):
                            for v in (0, 1):
                                for p in ps[u]:
                                    by_hm[hits_mask(g, q, a_bit, b_bit, v, p)] += qw
                    ac_arr = avoid_center[(g_idx, a_bit, b_bit)]
                    for mask in range(16):
                        ah = sum(by_hm[hm] for hm in range(16) if (hm & mask) == 0)
                        key = (ac_arr[mask], ah)
                        pair_weights[key] = pair_weights.get(key, 0) + gw * parity[mask]

        ac_vals = sorted({k[0] for k in pair_weights})
        ah_vals = sorted({k[1] for k in pair_weights})
        ac_pows = {v: [v ** i for i in range(n_deg + 1)] for v in ac_vals}
        ah_pows = {v: [v ** i for i in range(n_deg + 1)] for v in ah_vals}
        pw_by_ac = {}
        for (ac, ah), w in pair_weights.items():
            if w != 0:
                pw_by_ac.setdefault(ac, []).append((ah, w))

        tbl = [[0] * (n_deg + 1 - c) for c in range(n_deg + 1)]
        for c in range(n_deg + 1):
            ah_coeff = {}
            for ac, lst in pw_by_ac.items():
                vc = ac_pows[ac][c]
                if vc:
                    for ah, w in lst:
                        ah_coeff[ah] = ah_coeff.get(ah, 0) + w * vc
            row = tbl[c]
            items = [(ah_pows[ah], coeff) for ah, coeff in ah_coeff.items() if coeff]
            for h in range(n_deg + 1 - c):
                if c == 0 and h in (0, 1):
                    val = 0
                elif c == 1 and h == 0:
                    val = 2320
                else:
                    val = sum(coeff * pows[h] for pows, coeff in items)
                row[h] = val * pow1020[n_deg - c - h]
        guards_cache[canon_cut] = tbl
        return tbl

    def get_tree_leaves(r_height):
        b0 = [(False, 0, 0, 0, 1), (True, min(1, r_height), 0, max(0, r_height - 1), -1)]
        def join_list(lst):
            out = {}
            for u1, l1, r1, c1, s1 in lst:
                for u2, l2, r2, c2, s2 in lst:
                    key = (
                        u1 or u2,
                        l1 + (1 if u1 else 0),
                        r2 + (1 if u2 else 0),
                        c1 + c2 + max(r1, l2),
                    )
                    out[key] = out.get(key, 0) + s1 * s2
            return [(k[0], k[1], k[2], k[3], w) for k, w in out.items() if w != 0]
        return join_list(join_list(b0))

    def enumerate_run_slots(heights, start_cut):
        states = {((), start_cut, 0): 1}
        for h_slot in heights:
            leaves = get_tree_leaves(h_slot - 2)
            nxt = {}
            for (pat, u, d_acc), mult in states.items():
                for turn in (False, True):
                    v = (u[1], u[0]) if turn else u
                    for p_used, p_left, p_right, p_cost, l_sign in leaves:
                        out = (max(0, v[0] - 1), p_left)
                        out_phys = (out[1], out[0]) if turn else out
                        sym = (p_used, v[1] == 0, v[0] == 0)
                        step_d = p_cost + max(p_right, max(0, v[1] - 1))
                        key = (pat + (sym,), out_phys, d_acc + step_d)
                        nxt[key] = nxt.get(key, 0) + mult * l_sign
            states = {k: w for k, w in nxt.items() if w != 0}
        canon_states = {}
        for (pat, v_cut, d), mult in states.items():
            cv = (min(v_cut[0], v_cut[1]), max(v_cut[0], v_cut[1]))
            key = (pat, cv, d)
            canon_states[key] = canon_states.get(key, 0) + mult
        return {k: w for k, w in canon_states.items() if w != 0}

    raw_words = [
        (i, j, k, 12 - (i + j + k))
        for i in range(8)
        for j in range(8)
        for k in range(8)
        if 5 <= i + j + k <= 12
    ]
    words = [(w, (idx + 1) * 2025 // 315 - idx * 2025 // 315) for idx, w in enumerate(raw_words)]
    wt_by_pos_val = [[0] * 8 for _ in range(4)]
    for v, wt in words:
        for pos in range(4):
            wt_by_pos_val[pos][v[pos]] += wt
    lt_wt = [[sum(wt_by_pos_val[pos][:val]) for val in range(8)] for pos in range(4)]

    s0_tables = {}
    for s0_mask in range(16):
        s0 = [bool((s0_mask >> i) & 1) for i in range(4)]
        lose_all = [[0] * 315 for _ in range(5)]
        exits_all = [[0] * 315 for _ in range(5)]
        for t_idx, (t_w, _) in enumerate(words):
            lose_all[4][t_idx] = 2025
            for idx in range(4):
                l_sum, e_sum = 0, 0
                for v, v_wt in words:
                    ok = True
                    for j in range(idx, 4):
                        if s0[j] and not (v[j] < t_w[j]):
                            ok = False
                            break
                    if ok:
                        l_sum += v_wt
                    dep = 0
                    for j in range(idx, 4):
                        if s0[j] and t_w[j] <= v[j]:
                            break
                        if not s0[j]:
                            dep += 1 << (3 - j)
                    e_sum += dep * v_wt
                lose_all[idx][t_idx] = l_sum
                exits_all[idx][t_idx] = e_sum
        s0_tables[s0_mask] = (lose_all, exits_all)

    def compute_block_table(heights, a_const, next_table_fn, start_cuts, max_c):
        trans_by_cut = {u: enumerate_run_slots(heights, u) for u in start_cuts}
        all_end_cuts = sorted({v_cut for st in trans_by_cut.values() for (_, v_cut, _) in st})
        all_d = sorted({d for st in trans_by_cut.values() for (_, _, d) in st})
        next_tables = {v_cut: next_table_fn(v_cut) for v_cut in all_end_cuts}

        ad_pows = {d: [(a_const - d) ** k for k in range(n_deg + 1)] for d in all_d}
        vd_pairs = {(v_cut, d) for st in trans_by_cut.values() for (_, v_cut, d) in st}
        m_cache = {}
        for v_cut, d in vd_pairs:
            t_v = next_tables[v_cut]
            ad = ad_pows[d]
            m_vd = [[0] * (n_deg + 1 - i) for i in range(n_deg + 1)]
            for i in range(n_deg + 1):
                t_vi = t_v[i]
                row_m = m_vd[i]
                for m_idx in range(n_deg - i + 1):
                    cm = comb[m_idx]
                    row_m[m_idx] = sum(cm[j] * ad[m_idx - j] * t_vi[j] for j in range(m_idx + 1))
            m_cache[(v_cut, d)] = m_vd

        m_u_pat = {u: {} for u in start_cuts}
        all_pats = set()
        for u, st in trans_by_cut.items():
            by_pat = {}
            for (pat, v_cut, d), mult in st.items():
                by_pat.setdefault(pat, []).append((v_cut, d, mult))
            for pat, vdm_list in by_pat.items():
                m_pat = [[0] * (n_deg + 1 - i) for i in range(n_deg + 1)]
                for v_cut, d, mult in vdm_list:
                    m_vd = m_cache[(v_cut, d)]
                    for i in range(n_deg + 1):
                        dst, src = m_pat[i], m_vd[i]
                        for m_idx in range(n_deg + 1 - i):
                            dst[m_idx] += mult * src[m_idx]
                if any(any(row) for row in m_pat):
                    m_u_pat[u][pat] = m_pat
                    all_pats.add(pat)

        out_tables = {u: [[0] * (n_deg + 1 - c) for c in range(max_c + 1)] for u in start_cuts}
        sig_to_m = {}
        for pat in sorted(all_pats):
            s0_m = sum((1 << i) if pat[i][0] else 0 for i in range(4))
            lose_all, exits_all = s0_tables[s0_m]
            by_ab = {}
            for ti, (t_w, wt) in enumerate(words):
                a_v = exits_all[0][ti]
                b_v = lose_all[0][ti]
                x_v, y_v = 0, 0
                for i in range(4):
                    s1, s21, s22 = pat[i]
                    if s21:
                        lose_single = lt_wt[i][t_w[i]] if s1 else 2025
                        x_v += 8 * lose_single + (0 if s1 else 16200)
                    if s22:
                        x_v += 16200 + (1 << i) * exits_all[i + 1][ti]
                        y_v += (1 << i) * lose_all[i + 1][ti]
                ab_dict = by_ab.setdefault((a_v, b_v), {})
                ab_dict[(x_v, y_v)] = ab_dict.get((x_v, y_v), 0) + wt
            sig = tuple((ab, tuple(sorted(xy_d.items()))) for ab, xy_d in sorted(by_ab.items()))
            dst_u_map = sig_to_m.setdefault(sig, {})
            for u in start_cuts:
                if pat in m_u_pat[u]:
                    src_m = m_u_pat[u][pat]
                    if u not in dst_u_map:
                        dst_u_map[u] = [row[:] for row in src_m]
                    else:
                        dst_m = dst_u_map[u]
                        for i in range(n_deg + 1):
                            di, si = dst_m[i], src_m[i]
                            for m_idx in range(n_deg + 1 - i):
                                di[m_idx] += si[m_idx]

        for sig, u_map in sig_to_m.items():
            kernel_cf = [[[0] * (c + f + 1) for f in range(n_deg + 1 - c)] for c in range(max_c + 1)]
            for (a_v, b_v), xy_items in sig:
                sum_xy_f = [[0] * (f + 1) for f in range(n_deg + 1)]
                for (x_v, y_v), wt in xy_items:
                    p_poly = [wt]
                    for f in range(n_deg + 1):
                        dst_f = sum_xy_f[f]
                        for i, val in enumerate(p_poly):
                            dst_f[i] += val
                        if f < n_deg:
                            nxt = [0] * (f + 2)
                            for i, val in enumerate(p_poly):
                                nxt[i] += val * x_v
                                nxt[i + 1] += val * y_v
                            p_poly = nxt
                cur = sum_xy_f
                for c in range(max_c + 1):
                    row_c = kernel_cf[c]
                    max_f = n_deg - c
                    for f in range(max_f + 1):
                        dst = row_c[f]
                        for i, val in enumerate(cur[f]):
                            dst[i] += val
                    if c < max_c:
                        nxt_cur = []
                        for f in range(max_f):
                            src_p = cur[f]
                            nxt_p = [0] * (len(src_p) + 1)
                            for i, val in enumerate(src_p):
                                nxt_p[i] += val * a_v
                                nxt_p[i + 1] += val * b_v
                            nxt_cur.append(nxt_p)
                        cur = nxt_cur

            for c in range(max_c + 1):
                k_c = kernel_cf[c]
                for f in range(n_deg + 1 - c):
                    scale = pow32400[n_deg - c - f]
                    k_cf = [(i, v * scale) for i, v in enumerate(k_c[f]) if v]
                    if not k_cf:
                        continue
                    max_m = n_deg - c - f
                    for u, m_pat in u_map.items():
                        row_u = out_tables[u][c]
                        for m_idx in range(max_m + 1):
                            s_acc = 0
                            for i, kv in k_cf:
                                s_acc += kv * m_pat[i][m_idx]
                            h = f + m_idx
                            row_u[h] += comb[h][f] * s_acc

        return out_tables

    st_earlier = enumerate_run_slots([9, 8, 7, 6], (0, 0))
    later_cuts = sorted({v_cut for (_, v_cut, _) in st_earlier})
    later_tables = compute_block_table([5, 4, 3, 2], 56, get_guards_table, later_cuts, n_deg)
    earlier_tables = compute_block_table([9, 8, 7, 6], 256 - 77, lambda cut: later_tables[cut], [(0, 0)], 5)
    num_tbl = earlier_tables[(0, 0)]

    den0_28 = (1020 * (32400 ** 2)) ** 29
    nums = {}
    for c in range(6):
        cur = num_tbl[c][: 29 - c]
        arr = []
        for _ in range(29 - c):
            arr.append(cur[0] if cur[0] > 0 else 0)
            cur = [(cur[idx + 1] if idx + 1 < len(cur) else 0) - 256 * cur[idx] for idx in range(len(cur))]
        nums[c] = arr
    print(f"Built exact RimArithmetic price numerators (c < 6, c + h <= 28) from src/ in {time.time()-t0:.2f}s", flush=True)
    return nums, den0_28


def build_lane_tables():
    """Builds exact rounded lane tables A (b = 0..6), A7_peak (b = 7), and
    D8_peak (b = 8) directly from src/Alias29Alphabet.lean and
    src/Uniform2754ChainRimAction.lean.
    """
    t0 = time.time()
    alpha_text = (REPO / "src/Alias29Alphabet.lean").read_text()
    alpha = {
        name: int(re.search(rf"def {name} : Nat := (0x[0-9a-fA-F]+)", alpha_text).group(1), 16)
        for name in ("top", "second", "middle", "last")
    }
    specs = {
        0: (255, 7, alpha["top"]),
        1: (255, 6, alpha["second"]),
        7: (1445, 8, alpha["middle"]),
        8: (2025, 7, alpha["last"]),
    }
    vecs, cdfs = {}, {}
    for b_key, (rad, cap, blob) in specs.items():
        words = []
        m_sz = cap + 2
        grid = [[[[0] * m_sz for _ in range(m_sz)] for _ in range(m_sz)] for _ in range(m_sz)]
        for a in range(rad):
            w = (blob >> (16 * a)) & 0xFFFF
            d0, d1, d2, d3 = w & 0xF, (w >> 4) & 0xF, (w >> 8) & 0xF, (w >> 12) & 0xF
            words.append((d0, d1, d2, d3))
            grid[d0 + 1][d1 + 1][d2 + 1][d3 + 1] += 1
        for dim in range(4):
            s0, s1, s2, s3 = (1 if dim == 0 else 0), (1 if dim == 1 else 0), (1 if dim == 2 else 0), (1 if dim == 3 else 0)
            for i0 in range(s0, m_sz):
                for i1 in range(s1, m_sz):
                    for i2 in range(s2, m_sz):
                        for i3 in range(s3, m_sz):
                            grid[i0][i1][i2][i3] += grid[i0 - s0][i1 - s1][i2 - s2][i3 - s3]
        vecs[b_key] = (rad, cap, words)
        cdfs[b_key] = grid

    def quick_cat(u: int, b_key: int, n_val: int):
        _, cap, words = vecs[b_key]
        cdf = cdfs[b_key]
        hi_cap = cap + 1
        start = 4 if b_key == 0 else ((3 if u == 16 else (2 if u == 32 else 1)) if b_key == 1 else 0)
        centered_atoms = [(0, j, j, 1 << (3 - j), False) for j in range(4)] + [(0, 4, 4, 1, True)]
        general_atoms, late_atoms = [], []
        for i in range(start, 4):
            ai = [(0, 0, i, 16, False), (i, i + 1, 4, 16 * n_val, False)]
            for j in range(i + 1, 4):
                ai.append((i + 1, j, j, 1 << (3 - j + i + 1), False))
            ai.append((i + 1, 4, 4, 1 << (i + 1), True))
            general_atoms.extend(ai)
            if i >= 2:
                late_atoms.extend(ai)

        def eval_line(atoms, tq):
            st, fl = 0, 0
            for lo, hi, vis, rw, is_still in atoms:
                if rw == 0 or (vis < 4 and tq[vis] < hi_cap):
                    continue
                cnt = cdf[
                    tq[0] if lo <= 0 < hi else hi_cap
                ][
                    tq[1] if lo <= 1 < hi else hi_cap
                ][
                    tq[2] if lo <= 2 < hi else hi_cap
                ][
                    tq[3] if lo <= 3 < hi else hi_cap
                ]
                if is_still:
                    fl += rw * cnt
                else:
                    st += rw * cnt
            return (st, fl)

        slot_hist = []
        for x in range(16):
            b0, b1, b2, b3 = bool(x & 1), bool(x & 2), bool(x & 4), bool(x & 8)
            counts = {}
            for d0, d1, d2, d3 in words:
                tq = (d0 if b0 else hi_cap, d1 if b1 else hi_cap, d2 if b2 else hi_cap, d3 if b3 else hi_cap)
                tr = (eval_line(centered_atoms, tq), eval_line(general_atoms, tq), eval_line(late_atoms, tq))
                counts[tr] = counts.get(tr, 0) + 1
            slot_hist.append(counts)
        return slot_hist

    def sign_at(m: int, x: int, bit: int) -> int:
        xm = (x >> bit) & 1
        return (1 if xm else 0) if ((m >> bit) & 1) else (-1 if xm else 1)

    mix_sign = [
        [sign_at(m, x, 0) * sign_at(m, x, 1) * sign_at(m, x, 2) * sign_at(m, x, 3) for x in range(16)]
        for m in range(16)
    ]

    def build_slot_coeffs(slot_hist, max_q=28, max_n=25, t_zero_only=False):
        pack_b = 560
        pack_mask = (1 << pack_b) - 1
        slot_out = []
        for x in range(16):
            counts = slot_hist[x]
            if t_zero_only:
                by_l = {}
                for (l_lin, m_lin, _), fq in counts.items():
                    ms, mf = m_lin
                    arr = by_l.setdefault(l_lin, [0] * (max_n + 1))
                    p = fq
                    for l in range(max_n + 1):
                        arr[l] += p
                        if l < max_n:
                            p = p * ms + ((p * mf) << pack_b)
                packed_kl = [[0] * (min(max_n, max_q - k) + 1) for k in range(max_q + 1)]
                for (ls, lf), m_arr in by_l.items():
                    cur = m_arr
                    for k in range(max_q + 1):
                        max_l = min(max_n, max_q - k)
                        dst_k = packed_kl[k]
                        for l in range(max_l + 1):
                            dst_k[l] += cur[l]
                        if k < max_q:
                            nxt_max_l = min(max_n, max_q - (k + 1))
                            cur = [cur[l] * ls + ((cur[l] * lf) << pack_b) for l in range(nxt_max_l + 1)]
                out_x = []
                for k in range(max_q + 1):
                    out_k = []
                    for l in range(min(max_n, max_q - k) + 1):
                        val = packed_kl[k][l]
                        deg = k + l
                        coeffs = [0] * (deg + 1)
                        for j in range(deg + 1):
                            coeffs[j] = val & pack_mask
                            val >>= pack_b
                        assert val == 0
                        out_k.append([coeffs])
                    out_x.append(out_k)
                slot_out.append(out_x)
                continue

            by_lr = {}
            for (l_lin, m_lin, r_lin), fq in counts.items():
                ms, mf = m_lin
                arr = by_lr.setdefault((l_lin, r_lin), [0] * (max_n + 1))
                p = fq
                for l in range(max_n + 1):
                    arr[l] += p
                    if l < max_n:
                        p = p * ms + ((p * mf) << pack_b)
            by_r = {}
            for (l_lin, r_lin), m_arr in by_lr.items():
                ls, lf = l_lin
                grid_kl = by_r.get(r_lin)
                if grid_kl is None:
                    grid_kl = [[0] * (min(max_n, max_q - k) + 1) for k in range(max_q + 1)]
                    by_r[r_lin] = grid_kl
                cur = m_arr
                for k in range(max_q + 1):
                    max_l = min(max_n, max_q - k)
                    dst_k = grid_kl[k]
                    for l in range(max_l + 1):
                        dst_k[l] += cur[l]
                    if k < max_q:
                        nxt_max_l = min(max_n, max_q - (k + 1))
                        cur = [cur[l] * ls + ((cur[l] * lf) << pack_b) for l in range(nxt_max_l + 1)]
            packed_klt = [
                [[0] * (min(max_n - l, max_q - k - l) + 1) for l in range(min(max_n, max_q - k) + 1)]
                for k in range(max_q + 1)
            ]
            for (rs, rf), grid_kl in by_r.items():
                for k in range(max_q + 1):
                    src_k, dst_k = grid_kl[k], packed_klt[k]
                    for l in range(min(max_n, max_q - k) + 1):
                        max_t = min(max_n - l, max_q - k - l)
                        dst_l = dst_k[l]
                        p = src_k[l]
                        for t in range(max_t + 1):
                            dst_l[t] += p
                            if t < max_t:
                                p = p * rs + ((p * rf) << pack_b)
            out_x = []
            for k in range(max_q + 1):
                out_k = []
                for l in range(min(max_n, max_q - k) + 1):
                    out_l = []
                    src_l = packed_klt[k][l]
                    for t in range(min(max_n - l, max_q - k - l) + 1):
                        val = src_l[t]
                        deg = k + l + t
                        coeffs = [0] * (deg + 1)
                        for j in range(deg + 1):
                            coeffs[j] = val & pack_mask
                            val >>= pack_b
                        assert val == 0
                        out_l.append(coeffs)
                    out_k.append(out_l)
                out_x.append(out_k)
            slot_out.append(out_x)
        return slot_out

    def mix_slot_coeffs(slot_coeffs, m_slot: int, max_q=28, max_n=25, t_zero_only=False):
        signs = [(x, mix_sign[m_slot][x]) for x in range(16) if mix_sign[m_slot][x] != 0]
        out_m = []
        for k in range(max_q + 1):
            out_k = []
            for l in range(min(max_n, max_q - k) + 1):
                out_l = []
                max_t = 0 if t_zero_only else min(max_n - l, max_q - k - l)
                for t in range(max_t + 1):
                    deg = k + l + t
                    coeffs = [0] * (deg + 1)
                    for x, sgn in signs:
                        src = slot_coeffs[x][k][l][t]
                        if sgn == 1:
                            for j in range(deg + 1):
                                coeffs[j] += src[j]
                        else:
                            for j in range(deg + 1):
                                coeffs[j] -= src[j]
                    out_l.append(coeffs)
                out_k.append(out_l)
            out_m.append(out_k)
        return out_m

    def build_a_empty_from_slots(sc0, sc2, rad: int, t_zero_only=False):
        c0 = mix_slot_coeffs(sc0, 0, t_zero_only=t_zero_only)
        c2 = mix_slot_coeffs(sc2, 0, t_zero_only=t_zero_only)
        p_k = [(16 * rad) ** k for k in range(29)]
        p_n = [(16 * rad * 4096) ** n for n in range(26)]
        tbl = []
        for k in range(29):
            row_k = []
            for n in range(min(25, 28 - k) + 1):
                d_sc = p_k[k] * p_n[n] * rad
                row_n = []
                for t in range(1 if t_zero_only else (n + 1)):
                    l = n - t
                    arr0, arr2 = c0[k][l][t], c2[k][l][t]
                    row_t = []
                    for j in range(k + n + 1):
                        z0 = ceil_div((arr0[j] << UNIT_BITS) if arr0[j] > 0 else 0, d_sc)
                        if j == k + n:
                            z1 = 0
                        else:
                            diff = arr2[j] - arr0[j]
                            z1 = ceil_div((diff << UNIT_BITS) if diff > 0 else 0, d_sc * 2)
                        row_t.append((z0, z1))
                    row_n.append(row_t)
                row_k.append(row_n)
            tbl.append(row_k)
        return tbl

    a_b0 = build_a_empty_from_slots(
        build_slot_coeffs(quick_cat(16, 0, 0), t_zero_only=True),
        build_slot_coeffs(quick_cat(16, 0, 2), t_zero_only=True),
        255, t_zero_only=True,
    )
    a_b1 = {
        idx: build_a_empty_from_slots(
            build_slot_coeffs(quick_cat(u, 1, 0), t_zero_only=True),
            build_slot_coeffs(quick_cat(u, 1, 2), t_zero_only=True),
            255, t_zero_only=True,
        )
        for idx, u in enumerate((16, 32, 64))
    }
    sc7_0 = build_slot_coeffs(quick_cat(16, 7, 0))
    sc7_2 = build_slot_coeffs(quick_cat(16, 7, 2))
    a_b2_to_6 = build_a_empty_from_slots(sc7_0, sc7_2, 1445)

    rad7 = 1445
    p7_k = [(16 * rad7) ** k for k in range(29)]
    p7_n = [(16 * rad7 * 4096) ** n for n in range(26)]
    a7_peak = {m: [] for m in range(1, 16)}
    for m in range(1, 16):
        cm0, cm2 = mix_slot_coeffs(sc7_0, m), mix_slot_coeffs(sc7_2, m)
        for k in range(29):
            rk = []
            for n in range(min(25, 28 - k) + 1):
                d_sc = p7_k[k] * p7_n[n] * rad7
                rn = [0] * (k + n + 1)
                for t in range(n + 1):
                    l = n - t
                    arr0, arr2 = cm0[k][l][t], cm2[k][l][t]
                    for j in range(k + n + 1):
                        z0 = ceil_div((arr0[j] << UNIT_BITS) if arr0[j] > 0 else 0, d_sc)
                        z1 = 0 if j == k + n else ceil_div(((arr2[j] - arr0[j]) << UNIT_BITS) if arr2[j] > arr0[j] else 0, d_sc * 2)
                        if z0 + z1 > rn[j]:
                            rn[j] = z0 + z1
                rk.append(rn)
            a7_peak[m].append(rk)

    sc8_1 = build_slot_coeffs(quick_cat(16, 8, 1))
    rad8 = 2025
    p8_j = [(16 * rad8) ** j for j in range(29)]
    p8_b = [(16 * rad8 * 4096) ** b for b in range(26)]
    d8_peak = {v: [] for v in range(16)}
    for v in range(16):
        cv1 = mix_slot_coeffs(sc8_1, v)
        for j in range(29):
            rj = []
            for b in range(min(25, 28 - j) + 1):
                d_sc = p8_j[j] * p8_b[b] * rad8
                rb = [0] * (j + b + 1)
                for t in range(b + 1):
                    arr1 = cv1[j][b - t][t]
                    for c in range(j + b + 1):
                        val = ceil_div((arr1[c] << UNIT_BITS) if arr1[c] > 0 else 0, d_sc)
                        if val > rb[c]:
                            rb[c] = val
                rj.append(rb)
            d8_peak[v].append(rj)

    print(f"Built all lane tables from src/Alias29Alphabet.lean in {time.time()-t0:.2f}s", flush=True)
    return a_b0, a_b1, a_b2_to_6, a7_peak, d8_peak


def load_menu_helpers():
    """Unfolds WarmPolicy2752, MenuDP (frontRow, backRow), and History2754
    ticket/stamp DPs from src/Uniform2754ChainRimStack.lean,
    src/Uniform2754ChainRimMenu.lean, and src/Uniform2754Ordinary*.lean.
    """
    gaps_text = (REPO / "src/Uniform2754OrdinaryGapLimits.lean").read_text()
    wnum_text = (REPO / "src/Alias29WaveNumbers.lean").read_text()
    caps = {q: int(re.search(rf"def cap{q} : ℕ := (\d+)", gaps_text).group(1)) for q in range(3, 28)}
    caps[28] = int(re.search(r"def cap28 : ℕ := (\d+)", wnum_text).group(1))

    wpd_text = (REPO / "src/WarmPolicyData2752.lean").read_text()
    planes = [
        int(x, 0)
        for x in re.findall(
            r"0x[0-9a-fA-F]+|\d+",
            re.search(r"def planes : Array Nat := #\[(.*?)\]", wpd_text, re.S).group(1),
        )
    ]

    def expand_word(z: int) -> int:
        hi, out = 256, 0
        for _ in range(256):
            if z == 0:
                break
            lo = (z >> 4) % 256
            out += ((z % 16) * ((1 << (4 * natsub(hi, lo))) - 1) // 15) << (4 * lo)
            hi = lo
            z >>= 12
        return out

    data = [
        expand_word(int(x, 16))
        for x in re.findall(
            r"expand (0x[0-9a-fA-F]+)",
            re.search(r"def data : Array Nat := #\[(.*?)\]", wpd_text, re.S).group(1),
        )
    ]

    def rule(q: int, slot: int, h: int, r: int):
        if h == 0:
            return (1, 0)
        j = (h + (4 if slot >= 10 else 2)).bit_length() - 1
        idx_plane = (q - 3) * 12 + slot
        pl = planes[idx_plane] if 0 <= idx_plane < len(planes) else 0
        i = (pl >> (10 * j)) % 1024
        w = data[i] if 0 <= i < len(data) else 0
        op = (w >> (2 * natsub(r, 1))) % 4
        if op == 1:
            return (1, 0)
        if op == 2:
            return (2, (r + h - 1) // h)
        return (0, 0)

    win_cache = {}
    def wave_window(q: int, z: int, n: int, w: int) -> int:
        key = (q, n, w)
        if key in win_cache:
            return win_cache[key]
        bnd = (z // (65536 ** n)) % 4096
        res = min(w, bnd) if n == 0 else min(w, min(bnd, (q + wave_window(q, z, n - 1, 2 * w)) // 2 if w <= 1024 else w))
        win_cache[key] = res
        return res

    def wave_residual(q, z, t, h, w):
        return 0 if t + h == 46 else wave_window(q, z, 46 - (t + h), w)

    def wave_amount(w, h, i, x):
        d = 1 << (h - i - 1)
        val = min(w, (2 * x + 1) * d) - max(0, (2 * x - 1) * d)
        return val if val > 0 else 0

    def second_fee(i, x):
        d = 1 << (10 - i - 1)
        val = min(768, (2 * x + 1) * d) - max(512, (2 * x - 1) * d)
        return val if val > 0 else 0

    def options_set(j_ceil, j, n):
        half, sub = (1 << j) // 2, 1 << (9 - j_ceil)
        return {x for x in range(half + 1) if natsub(wave_amount(512, 10, j, x), sub) == n}

    def offsets_512(j, n):
        return {x for x in range(1 << j) if natsub(wave_amount(512, 10, j, x), 2) == n}

    def strip_offsets(j, n):
        return {x for x in range(1, 1 << j) if natsub(second_fee(j, x), 2) == n}

    def repeated_fee(i, j, d_set, flag):
        if flag:
            return Fraction(1 << j, 1 << min(9 if (0 in d_set) else 10, natsub(44, i + 1)))
        return Fraction(len(d_set), 1)

    cat_cache = {}
    def get_catalogue(d, j_ceil):
        if (d, j_ceil) not in cat_cache:
            s = set()
            for j in range(min(9, j_ceil + 1)):
                for a in range((1 << j) // 2 + 1):
                    s.add((d, j, natsub(wave_amount(512, 10, j, a), 2)))
            cat_cache[(d, j_ceil)] = sorted(s)
        return cat_cache[(d, j_ceil)]

    def ticket_credit(t, j_ceil):
        return natsub(t[2] + 2, 1 << (9 - j_ceil))

    def early_unit(t, flag):
        return repeated_fee(28 + t[0], t[1], options_set(8, t[1], t[2]), flag)

    def late_unit(t, flag):
        return repeated_fee(32 + t[0], t[1], options_set(8, t[1], t[2]), flag)

    def slot_units_2(t):
        d, j, _ = t
        return 0 if 4 + d + j < 9 else (1 << natsub(11, max(1 + d + j, 9)))

    def first_menu(d, far, credit, flag):
        tot = Fraction(0)
        for j in range(1, 9):
            d_set = strip_offsets(j, credit) if far else offsets_512(j, credit)
            if d_set:
                tot += repeated_fee(28 + d, j, d_set, flag)
        return tot

    def anchor_fee(d, flag):
        return repeated_fee(28 + d, 0, {0}, flag)

    def cif_early(k_pad, f0, f1):
        c0 = max(f0, k_pad * f1)
        return (ceil_frac(abs(c0) * 1024), ceil_frac(abs(f1) * 1024))

    def cif_late(k_pad, l0, l1, fr0, fr1):
        c10, c20 = max(l0, k_pad * l1), max(fr0 / 2048, k_pad * (fr1 / 2048))
        return (
            ceil_frac(abs(c10) * 1024),
            ceil_frac(abs(l1) * 1024),
            ceil_frac(abs(c20) * (1024 * 2048)),
            ceil_frac(abs(fr1 / 2048) * (1024 * 2048)),
        )

    round_fact = [((1 << (PRECISION_BITS * mm)) + math.factorial(mm) - 1) // math.factorial(mm) for mm in range(30)]
    def round_up_1(p, d):
        return ((p << PRECISION_BITS) + d - 1) // d

    levels = [0, 2, 6, 14, 30, 62, 126, 254]
    lower_map = {h: max([v for v in levels if v < h], default=0) for h in [0] + levels}
    stamp_bands = {h: [j for j in levels if 0 < j <= h] for h in [0] + levels}

    def wide_demand(q, z, s, d, j_ceil):
        t = s + d + 1
        if t <= 34:
            return natsub(natsub(512, (wave_residual(q, z, t, 11, 1024) + 1) // 2), q * (1 << natsub(9, j_ceil)))
        return natsub(natsub(512, wave_residual(q, z, t, 10, 512)), q * (1 << natsub(9, j_ceil)))

    def wide_invoice(q, z, s, d, n):
        j_ceil = 8 if s + d + 1 <= 34 else min(7, natsub(8, d) + (1 if n <= 10 else 0) + (1 if n <= 5 else 0))
        return natsub(wide_demand(q, z, s, d, j_ceil), n * natsub(1 << (d + 1), 1 << natsub(9, j_ceil)))

    def floor_due(q, z, d, n):
        return min(wide_invoice(q, z, 32, d, i) for i in range(n + 1))

    def ceiling_depth(d):
        return 8 if (32 + d + 1 <= 34) else 7

    def second_need(q, z, t, w):
        return natsub(natsub(w, wave_residual(q, z, t, 10, w)), q * 2)

    first_masks = {0: [1, 3, 5, 7, 9, 11, 13, 15], 1: [2, 6, 10, 14], 2: [4, 12], 3: [8]}
    all_dm = [(d, mm) for d in range(4) for mm in first_masks[d]]

    early_sup_fracs = {}
    for i in range(4):
        cat = get_catalogue(i, 8)
        heights = sorted({ticket_credit(t, 8) for t in cat})
        ceil_h = max(heights) if heights else 0
        bands_map = {h: [v for v in heights if 0 < v <= h] for h in [0] + heights}
        down_map = {h: max([v for v in heights if v < h], default=0) for h in [0] + heights}
        fracs = {}
        for h in heights:
            sub_c = [t for t in cat if ticket_credit(t, 8) == h]
            if sub_c:
                fracs[h] = (
                    sum((early_unit(t, False) for t in sub_c), Fraction(0)),
                    sum((early_unit(t, True) for t in sub_c), Fraction(0)),
                )
        early_sup_fracs[i] = (bands_map, down_map, ceil_h, fracs)

    stamp_fracs = {
        (d, far, vc): (first_menu(d, far, vc, False), first_menu(d, far, vc, True))
        for d in range(4)
        for far in (False, True)
        for vc in levels
        if vc > 0
    }
    anc_fracs = {d: (anchor_fee(d, False), anchor_fee(d, True)) for d in range(4)}

    late_sup_fracs = {}
    for i in range(4):
        j_ceil = ceiling_depth(i)
        cat = get_catalogue(i, j_ceil)
        heights = sorted({ticket_credit(t, j_ceil) for t in cat})
        ceil_h = max(heights) if heights else 0
        bands_map = {h: [vv for vv in heights if 0 < vv <= h] for h in [0] + heights}
        down_map = {h: max([vv for vv in heights if vv < h], default=0) for h in [0] + heights}
        fracs = {}
        for h in heights:
            sub_c = [t for t in cat if ticket_credit(t, j_ceil) == h]
            if sub_c:
                l0 = sum((late_unit(t, False) for t in sub_c), Fraction(0))
                l1 = sum((late_unit(t, True) for t in sub_c), Fraction(0))
                fr0 = sum((Fraction(slot_units_2(t)) * late_unit(t, False) for t in sub_c), Fraction(0))
                fr1 = sum((Fraction(slot_units_2(t)) * late_unit(t, True) for t in sub_c), Fraction(0))
                fracs[h] = (l0, l1, fr0, fr1, cif_late(12, l0, l1, fr0, fr1))
        late_sup_fracs[i] = (bands_map, down_map, ceil_h, fracs)

    def build_fb(q: int):
        z = caps[q]
        k_pad_true = max(104, 32 + 6 * natsub(q, 1))
        active_bigs = (False, True) if q >= 13 else (False,)
        intern_pool = {}
        def intern(tbl):
            return intern_pool.setdefault(tbl, tbl)

        e_one_dyn = ((1,),)

        def pad_early(poly, deg_lim):
            return intern(tuple(poly[n] if n < len(poly) else (0,) * (n + 1) for n in range(deg_lim + 1)))

        def conv_early_dyn(pa, pb, deg_lim):
            la, lb = len(pa), len(pb)
            out_len = min(deg_lim + 1, la + lb - 1)
            out = [[0] * (n + 1) for n in range(out_len)]
            nz_b = [(nb, [(jb, v) for jb, v in enumerate(pb[nb]) if v]) for nb in range(min(lb, out_len)) if any(pb[nb])]
            for na in range(min(la, out_len)):
                ra = pa[na]
                if not any(ra):
                    continue
                max_nb = out_len - 1 - na
                for ja, va in enumerate(ra):
                    if not va:
                        continue
                    for nb, b_items in nz_b:
                        if nb > max_nb:
                            break
                        dst = out[na + nb]
                        for jb, vb in b_items:
                            dst[ja + jb] += va * vb
            while len(out) > 1 and not any(out[-1]):
                out.pop()
            return tuple(tuple(r) for r in out)

        def make_early_one_cooker(bands_map, down_map, quote_fn, v_ab_map, deg_lim):
            v_pows = {}
            for hv, (ta, tb) in v_ab_map.items():
                pows = [(round_fact[0],)]
                cur = [1]
                for mm in range(1, deg_lim + 1):
                    nxt = [0] * (mm + 1)
                    for j, cv in enumerate(cur):
                        nxt[j] += cv * ta
                        nxt[j + 1] += cv * tb
                    cur = nxt
                    rf = round_fact[mm]
                    pows.append(tuple(cv * rf for cv in cur))
                v_pows[hv] = pows

            memo = {}
            def rec(h: int, k: int):
                if k == 0:
                    return e_one_dyn
                key = (h, k)
                if key in memo:
                    return memo[key]
                mv, c = quote_fn(h, k)
                if mv == 0:
                    res = e_one_dyn
                elif mv == 1:
                    subs = []
                    max_len = 1
                    for v in bands_map[h]:
                        ab = v_ab_map.get(v)
                        if ab is None:
                            continue
                        sub = rec(h, k - v if k > v else 0)
                        lim_n = min(len(sub), deg_lim)
                        if lim_n + 1 > max_len:
                            max_len = lim_n + 1
                        rf = round_up_1(v if v < k else k, k)
                        subs.append((sub, lim_n, ab[0] * rf, ab[1] * rf))
                    acc = [[0] * (n + 1) for n in range(max_len)]
                    for sub, lim_n, ta_f, tb_f in subs:
                        for n in range(lim_n):
                            sn = sub[n]
                            dst = acc[n + 1]
                            for j, sv in enumerate(sn):
                                if sv:
                                    dst[j] += sv * ta_f
                                    dst[j + 1] += sv * tb_f
                    while len(acc) > 1 and not any(acc[-1]):
                        acc.pop()
                    res = tuple(tuple(r) for r in acc)
                else:
                    if k <= c * h:
                        pows = v_pows.get(h)
                        dh = down_map[h]
                        acc = [[0]]
                        for mm in range(min(c, deg_lim) + 1):
                            if mm > 0 and pows is None:
                                break
                            pw = (1,) if mm == 0 else pows[mm]
                            cur = e_one_dyn if k <= mm * h else rec(dh, k - mm * h)
                            lim_n = min(len(cur), deg_lim + 1 - mm)
                            need_len = lim_n + mm
                            while len(acc) < need_len:
                                acc.append([0] * (len(acc) + 1))
                            for n in range(lim_n):
                                cn = cur[n]
                                dst = acc[n + mm]
                                for j, cv in enumerate(cn):
                                    if cv:
                                        for dj, pv in enumerate(pw):
                                            dst[j + dj] += cv * pv
                        while len(acc) > 1 and not any(acc[-1]):
                            acc.pop()
                        res = tuple(tuple(r) for r in acc)
                    else:
                        res = e_one_dyn
                memo[key] = res
                return res
            return rec

        due_early = [natsub(wide_demand(q, z, 28, i, 8), q * ((1 << (i + 1)) - 2)) for i in range(4)]
        front_row = {}
        for big in active_bigs:
            deg_lim = q if big else min(12, q)
            kp = k_pad_true if big else 170
            slot_early = {}
            for i in range(1, 4):
                b_map, d_map, ceil_h, fracs = early_sup_fracs[i]
                v_ab = {h: cif_early(kp, f0, f1) for h, (f0, f1) in fracs.items()}
                ck = make_early_one_cooker(b_map, d_map, lambda h, r, ii=i: rule(q, 4 + ii, h, r), v_ab, deg_lim)
                slot_early[i] = ck(ceil_h, due_early[i])

            stack_fees = {}
            for d, mm in all_dm:
                slots = [i for i in range(4) if ((mm >> i) & 1) and d < i]
                cur = e_one_dyn
                for i in reversed(slots):
                    cur = conv_early_dyn(slot_early[i], cur, deg_lim)
                stack_fees[(d, mm)] = cur

            init_rows_big = {}
            for d in range(4):
                v_near = {vc: cif_early(kp, *stamp_fracs[(d, False, vc)]) for vc in levels if vc > 0}
                v_far = {vc: cif_early(kp, *stamp_fracs[(d, True, vc)]) for vc in levels if vc > 0}
                ck_near = make_early_one_cooker(stamp_bands, lower_map, lambda h, r, dd=d: rule(q, dd, h, r), v_near, deg_lim)
                ck_far = make_early_one_cooker(stamp_bands, lower_map, lambda h, r, dd=d: rule(q, dd, h, r), v_far, max(0, deg_lim - 1))
                ta_a, tb_a = cif_early(kp, *anc_fracs[d])
                ata, atb = ta_a << PRECISION_BITS, tb_a << PRECISION_BITS

                step_h = (1 << (d + 1)) - 2
                base_near = second_need(q, z, 28 + d + 1, 512)
                base_far = natsub(natsub(256, wave_window(q, z, 36 - (28 + d + 1), 256)), q * 2)

                stamp_combo_cache = {}
                conv_dm_cache = {}
                for k_val in range(q + 1):
                    h_sub = k_val * step_h
                    rn, rf = natsub(base_near, h_sub), natsub(base_far, h_sub)
                    if (rn, rf) not in stamp_combo_cache:
                        tn = ck_near(254, rn)
                        tf = ck_far(254, rf)
                        c_len = min(deg_lim + 1, max(len(tn), len(tf) + 1 if deg_lim >= 1 else 1))
                        comb_rows = [[0] * (n + 1) for n in range(c_len)]
                        for n in range(min(len(tn), c_len)):
                            for j, v in enumerate(tn[n]):
                                comb_rows[n][j] += v
                        if deg_lim >= 1:
                            for n in range(1, min(len(tf) + 1, c_len)):
                                row = comb_rows[n]
                                for j, fv in enumerate(tf[n - 1]):
                                    if fv:
                                        row[j] += fv * ata
                                        row[j + 1] += fv * atb
                        while len(comb_rows) > 1 and not any(comb_rows[-1]):
                            comb_rows.pop()
                        stamp_combo_cache[(rn, rf)] = tuple(tuple(r) for r in comb_rows)
                    sc = stamp_combo_cache[(rn, rf)]
                    for mm in first_masks[d]:
                        if (rn, rf, mm) not in conv_dm_cache:
                            conv_dm_cache[(rn, rf, mm)] = pad_early(conv_early_dyn(sc, stack_fees[(d, mm)], deg_lim), deg_lim)
                        init_rows_big[(d, mm, k_val)] = conv_dm_cache[(rn, rf, mm)]

            for k_val in range(q + 1):
                if q >= 13 and big:
                    by_card = {}
                    for d, mm in all_dm:
                        by_card.setdefault(bin(mm).count("1"), []).append(init_rows_big[(d, mm, k_val)])
                    sup_card = {
                        cm: intern(tuple(tuple(max(tbl[l][j] for tbl in tables) for j in range(l + 1)) for l in range(deg_lim + 1)))
                        for cm, tables in by_card.items()
                    }
                    for d, mm in all_dm:
                        front_row[(d, mm, k_val, True)] = sup_card[bin(mm).count("1")]
                else:
                    for d, mm in all_dm:
                        front_row[(d, mm, k_val, big)] = init_rows_big[(d, mm, k_val)]

        l_one_dyn = (((1,),),)

        def pad_late(ltbl, deg_lim):
            return intern(tuple(
                ltbl[e] if e < len(ltbl) else tuple((0,) * (e + 1) for _ in range(e + 1))
                for e in range(deg_lim + 1)
            ))

        def make_single_late_cooker(bands_map, down_map, quote_fn, v_tp_map, deg_lim, force_pos: bool):
            def push_acc(acc, tp, y_tbl, lim_n, mult):
                t0a, t0b, t0c, t0d, t1a, t1b, t1c, t1d = tp
                if mult != 1:
                    t0a *= mult; t0b *= mult; t0c *= mult; t0d *= mult
                    t1a *= mult; t1b *= mult; t1c *= mult; t1d *= mult
                if lim_n > 0:
                    y00 = y_tbl[0][0][0]
                    if y00:
                        a1 = acc[1]
                        if force_pos:
                            a1[0][0] += y00 * t1a; a1[0][1] += y00 * t1b
                            a1[1][0] += y00 * t1c; a1[1][1] += y00 * t1d
                        else:
                            a1[0][0] += y00 * t0a; a1[0][1] += y00 * t0b
                            a1[1][0] += y00 * t0c; a1[1][1] += y00 * t0d
                for n in range(1, lim_n):
                    yn = y_tbl[n]
                    dst = acc[n + 1]
                    for s in range(n + 1):
                        yns = yn[s]
                        d0, d1 = dst[s], dst[s + 1]
                        for j, v in enumerate(yns):
                            if v:
                                d0[j] += v * t1a
                                d0[j + 1] += v * t1b
                                d1[j] += v * t1c
                                d1[j + 1] += v * t1d

            def push_once(tp, y_tbl):
                lim_n = min(len(y_tbl), deg_lim)
                if lim_n == 0:
                    return l_one_dyn[:0]
                acc = [[[0] * (e + 1) for _ in range(e + 1)] for e in range(lim_n + 1)]
                push_acc(acc, tp, y_tbl, lim_n, 1)
                return tuple(tuple(tuple(r) for r in es) for es in acc)

            memo = {}
            def rec(h: int, k: int):
                if k == 0:
                    return l_one_dyn
                key = (h, k)
                if key in memo:
                    return memo[key]
                mv, c = quote_fn(h, k)
                if mv == 0:
                    res = l_one_dyn
                elif mv == 1:
                    subs = []
                    max_len = 1
                    for v in bands_map[h]:
                        tp = v_tp_map.get(v)
                        if tp is None:
                            continue
                        sub = rec(h, k - v if k > v else 0)
                        lim_n = min(len(sub), deg_lim)
                        if lim_n + 1 > max_len:
                            max_len = lim_n + 1
                        subs.append((tp, sub, lim_n, round_up_1(v if v < k else k, k)))
                    acc = [[[0] * (e + 1) for _ in range(e + 1)] for e in range(max_len)]
                    for tp, sub, lim_n, mult in subs:
                        push_acc(acc, tp, sub, lim_n, mult)
                    while len(acc) > 1 and not any(any(r) for r in acc[-1]):
                        acc.pop()
                    res = tuple(tuple(tuple(r) for r in es) for es in acc)
                else:
                    if k <= c * h:
                        tp = v_tp_map.get(h)
                        dh = down_map[h]
                        max_m = min(c, deg_lim)
                        base_pows = [l_one_dyn]
                        if tp is not None:
                            for _ in range(max_m):
                                base_pows.append(push_once(tp, base_pows[-1]))
                        acc = [[[0]]]
                        for mm in range(max_m + 1):
                            if mm > 0 and tp is None:
                                break
                            if k <= mm * h:
                                cur = base_pows[mm]
                            else:
                                cur = rec(dh, k - mm * h)
                                for _ in range(mm):
                                    cur = push_once(tp, cur)
                            lim_e = min(len(cur), deg_lim + 1)
                            while len(acc) < lim_e:
                                e_new = len(acc)
                                acc.append([[0] * (e_new + 1) for _ in range(e_new + 1)])
                            rf = round_fact[mm]
                            for e in range(lim_e):
                                ce, ae = cur[e], acc[e]
                                for s in range(e + 1):
                                    ces, aes = ce[s], ae[s]
                                    for j, val in enumerate(ces):
                                        if val:
                                            aes[j] += val * rf
                        while len(acc) > 1 and not any(any(r) for r in acc[-1]):
                            acc.pop()
                        res = tuple(tuple(tuple(r) for r in es) for es in acc)
                    else:
                        res = l_one_dyn
                memo[key] = res
                return res
            return rec

        def apply_late_slot(f0, f1, base_x, deg_lim):
            c0 = base_x[0][0][0]
            has_pos = len(base_x) > 1 and any(any(any(r) for r in base_x[e]) for e in range(1, len(base_x)))
            if not has_pos:
                if c0 == 1:
                    return f0
                if c0 == 0:
                    return l_one_dyn[:1] if f0[0][0][0] == 0 else (((0,),),)
            out_len = min(deg_lim + 1, max(len(f0) if c0 else 1, (len(f1) + len(base_x) - 1) if has_pos else 1))
            out = [[[0] * (e + 1) for _ in range(e + 1)] for e in range(out_len)]
            if c0:
                for e in range(min(len(f0), out_len)):
                    fe, oe = f0[e], out[e]
                    for s in range(e + 1):
                        fes, oes = fe[s], oe[s]
                        for j, val in enumerate(fes):
                            if val:
                                oes[j] += c0 * val
            if has_pos:
                nz_b = []
                for eb in range(1, min(len(base_x), out_len)):
                    items_eb = [
                        (sb, [(jb, v) for jb, v in enumerate(base_x[eb][sb]) if v])
                        for sb in range(eb + 1)
                        if any(base_x[eb][sb])
                    ]
                    if items_eb:
                        nz_b.append((eb, items_eb))
                for ea in range(min(len(f1), out_len - 1)):
                    fa = f1[ea]
                    max_eb = out_len - 1 - ea
                    for sa in range(ea + 1):
                        fas = fa[sa]
                        if not any(fas):
                            continue
                        for ja, va in enumerate(fas):
                            if not va:
                                continue
                            for eb, items_eb in nz_b:
                                if eb > max_eb:
                                    break
                                dst_e = out[ea + eb]
                                for sb, j_list in items_eb:
                                    dst_es = dst_e[sa + sb]
                                    for jb, vb in j_list:
                                        dst_es[ja + jb] += va * vb
            while len(out) > 1 and not any(any(r) for r in out[-1]):
                out.pop()
            return tuple(tuple(tuple(r) for r in es) for es in out)

        due_late_q = [floor_due(q, z, i, q) for i in range(4)]
        max_n_late = min(11, q)
        allowed_nv = [(nl, v) for v in range(16) for nl in range((max_n_late + 1) if v in (4, 8) else 1)]

        def last_key(nl, v):
            if v in (4, 8):
                bnd = nl if nl <= 5 else (6 if nl == 10 else 7)
                spec = bin(bnd & 7).count("1") + (1 if (v & 8) else 0)
                return (1, spec) if (nl <= 5 or nl in (10, 11)) else (nl + 2, spec)
            return (0, bin(v).count("1"))

        back_row = {}
        for big in active_bigs:
            deg_lim = q if big else min(12, q)
            kp1 = k_pad_true if big else 104
            ck0_by_i, f0_q, f1_q = {}, {}, {}
            for i in range(4):
                b_map, d_map, ceil_h, fracs = late_sup_fracs[i]
                v_map = {h: (*c12, *cif_late(kp1, l0, l1, fr0, fr1)) for h, (l0, l1, fr0, fr1, c12) in fracs.items()}
                ck0 = make_single_late_cooker(b_map, d_map, lambda h, r, ii=i: rule(q, 8 + ii, h, r), v_map, deg_lim, False)
                ck0_by_i[i] = (ceil_h, ck0)
                f0_q[i] = ck0(ceil_h, due_late_q[i])
                if i < 3:
                    ck1 = make_single_late_cooker(b_map, d_map, lambda h, r, ii=i: rule(q, 8 + ii, h, r), v_map, deg_lim - 1 if deg_lim > 0 else 0, True)
                    f1_q[i] = ck1(ceil_h, due_late_q[i])

            trie = {0: l_one_dyn}
            for i in (3, 2, 1, 0):
                bit = 1 << i
                dq = due_late_q[i]
                for mask_hi, base_cur in list(trie.items()):
                    if dq == 0:
                        trie[mask_hi | bit] = base_cur
                    elif mask_hi == 0:
                        trie[mask_hi | bit] = f0_q[i]
                    else:
                        trie[mask_hi | bit] = apply_late_slot(f0_q[i], f1_q[i], base_cur, deg_lim)

            tail_padded = {v: pad_late(trie[v], deg_lim) for v in range(16)}
            iso_cache = {}
            final_rows_big = {}
            for nl, v in allowed_nv:
                if v in (4, 8):
                    i0 = 2 if v == 4 else 3
                    fd = floor_due(q, z, i0, nl)
                    if (i0, fd) not in iso_cache:
                        ceil_h, ck0 = ck0_by_i[i0]
                        iso_cache[(i0, fd)] = pad_late(ck0(ceil_h, fd), deg_lim)
                    final_rows_big[(nl, v)] = iso_cache[(i0, fd)]
                else:
                    final_rows_big[(nl, v)] = tail_padded[v]

            if q >= 13:
                by_lk = {}
                for nl, v in allowed_nv:
                    by_lk.setdefault(last_key(nl, v), []).append(final_rows_big[(nl, v)])
                sup_lk = {
                    lk: intern(tuple(
                        tuple(tuple(max(tbl[e][s][j] for tbl in tables) for j in range(e + 1)) for s in range(e + 1))
                        for e in range(deg_lim + 1)
                    ))
                    for lk, tables in by_lk.items()
                }
                for nl, v in allowed_nv:
                    lk_sup = sup_lk[last_key(nl, v)]
                    if big:
                        back_row[(nl, v, True)] = lk_sup
                    else:
                        raw_tbl = final_rows_big[(nl, v)]
                        back_row[(nl, v, False)] = intern(tuple(
                            tuple(lk_sup[e][s] if s >= 4 else raw_tbl[e][s] for s in range(e + 1))
                            for e in range(deg_lim + 1)
                        ))
            else:
                for nl, v in allowed_nv:
                    back_row[(nl, v, False)] = final_rows_big[(nl, v)]

        return front_row, back_row, first_masks, all_dm

    return build_fb


def build_evaluator():
    common_price, unit_cap = load_outer_constants()
    price_nums, den0 = compute_price_nums_scaled28()
    a_b0, a_b1, a_b2_to_6, a7_peak, d8_peak = build_lane_tables()
    build_fb = load_menu_helpers()

    comb = [[math.comb(n, k) for k in range(n + 1)] for n in range(30)]
    fact = [math.factorial(n) for n in range(30)]
    desc = [[math.perm(n, r) if r <= n else 0 for r in range(30)] for n in range(30)]

    picks_cache = {}
    def get_picks(n_rem: int, g: int, m: int, r: int) -> int:
        key = (n_rem, g, m, r)
        if key not in picks_cache:
            y = min(n_rem, g)
            z = min(y, m)
            tot = 0
            for x in range(z + 1):
                cx = comb[z][x] << (2 * x)
                for w in range(y - z + 1):
                    xw = x + w
                    if xw <= r and r - xw <= n_rem - y:
                        tot += cx * (comb[y - z][w] << w) * comb[n_rem - y][r - xw]
            picks_cache[key] = tot
        return picks_cache[key]

    def forward_paired_step_int(state_ints: dict, denom: int, q: int, r_num: int, r_den: int, a_tbl):
        r_num_pows = [r_num ** i for i in range(q + 1)]
        r_den_pows = [r_den ** i for i in range(q + 1)]

        s1a = {}
        for (lit, one, two, three, m1, m2, m3), w_s in state_ints.items():
            if not w_s:
                continue
            sz = lit + one + two + three
            f_free = q - sz
            um3 = three - m3
            w_base = w_s * r_den_pows[sz]
            for t3 in range(min(25, m3) + 1):
                key = (lit, one, two, f_free, um3, m1, m2, t3)
                s1a[key] = s1a.get(key, 0) + w_base * (comb[m3][t3] << (2 * t3))

        s1b = {}
        for (lit, one, two, f_free, um3, m1, m2, t3), wt in s1a.items():
            for e3 in range(min(25 - t3, um3) + 1):
                key = (lit, one, two, f_free, m1, m2, t3 + e3)
                s1b[key] = s1b.get(key, 0) + wt * (comb[um3][e3] << e3)

        s1c = {}
        for (lit, one, two, f_free, m1, m2, y_val), wt in s1b.items():
            for e_val in range(min(25 - y_val, f_free) + 1):
                key = (lit, one, two, m1, m2, y_val + e_val)
                s1c[key] = s1c.get(key, 0) + wt * comb[f_free][e_val] * r_num_pows[e_val] * r_den_pows[f_free - e_val]

        s2a = {}
        for (lit, one, two, m1, m2, ye), wt in s1c.items():
            um2 = two - m2
            for tm in range(min(25 - ye, m2) + 1):
                key = (lit, one, um2, m1, m2 - tm, ye + tm, tm)
                s2a[key] = s2a.get(key, 0) + wt * (comb[m2][tm] << (2 * tm))

        s2b = {}
        for (lit, one, um2, m1, new_m3, yetm, tm), wt in s2a.items():
            for e2 in range(min(25 - yetm, um2) + 1):
                new_three = new_m3 + (um2 - e2)
                key = (lit, one, new_three, m1, new_m3, yetm + e2, tm + e2)
                s2b[key] = s2b.get(key, 0) + wt * (comb[um2][e2] << e2)

        nxt = {}
        for (lit, one, new_three, m1, new_m3, n_val, t_val), w_tot in s2b.items():
            a_lnt = a_tbl[lit][n_val][t_val]
            k_tot = lit + n_val
            for j in range(k_tot + 1):
                z0, z1 = a_lnt[j]
                new_one = k_tot - j
                if z0:
                    st0 = (j, new_one, one, new_three, 0, m1, new_m3)
                    nxt[st0] = nxt.get(st0, 0) + w_tot * z0
                if z1:
                    st1 = (j, new_one, one, new_three, 1, m1, new_m3)
                    nxt[st1] = nxt.get(st1, 0) + w_tot * z1
        return nxt, denom * (r_den ** q) * UNIT_500

    def eval_common_pair_row(t_idx: int) -> Fraction:
        t0 = time.time()
        q = t_idx + 1

        widths = [16, 32, 64]
        rates_b12 = [(16, 15), (32, 31), (64, 63)]
        dist_b3_frac = {}
        for k_idx in range(3):
            u = widths[k_idx]
            outer_mult = common_price(k_idx, t_idx) * unit_cap[k_idx] * (10 ** 6)
            init_ints = {(i, 0, 0, 0, 0, 0, 0): comb[q][i] * ((u - 1) ** (q - i)) for i in range(1, q + 1)}
            st, den = init_ints, u ** q
            st, den = forward_paired_step_int(st, den, q, 1, 1, a_b0)
            rn, rd = rates_b12[k_idx]
            st, den = forward_paired_step_int(st, den, q, rn, rd, a_b1[k_idx])
            st, den = forward_paired_step_int(st, den, q, rn, rd, a_b2_to_6)
            scale_k = outer_mult / den
            for s_key, v_int in st.items():
                if v_int:
                    dist_b3_frac[s_key] = dist_b3_frac.get(s_key, Fraction(0)) + scale_k * v_int

        common_den = 1
        for val in dist_b3_frac.values():
            common_den = math.lcm(common_den, val.denominator)
        st_ints = {k: (v.numerator * (common_den // v.denominator)) for k, v in dist_b3_frac.items() if v}
        den = common_den

        for rn, rd in ((31, 30), (481, 480), (1, 1), (1, 1)):
            st_ints, den = forward_paired_step_int(st_ints, den, q, rn, rd, a_b2_to_6)
        t_pref = time.time()

        front_row, back_row, _, all_dm = build_fb(q)
        t_fb = time.time()

        md_short = min(12, q)
        short_extra_shift = 84 * (q - md_short)
        qp1 = q + 1

        def build_short_p_from_tbl(tbl):
            by_r = []
            for r in range(md_short + 1):
                lst = []
                for d_len in range(r, md_short + 1):
                    shift = 42 * (md_short - d_len)
                    row_d = tbl[d_len]
                    yl = [(j1 - r, (row_d[j1] * comb[j1][r]) << shift) for j1 in range(r, d_len + 1) if row_d[j1]]
                    if yl:
                        lst.append((d_len, yl))
                by_r.append(lst)
            return by_r

        def build_short_t_from_tbl(tbl, s: int):
            if s > md_short:
                return ()
            by_r = []
            for r in range(md_short - s + 1):
                lst = []
                for e_len in range(s + r, md_short + 1):
                    shift = 42 * (md_short - e_len)
                    df = desc[e_len - s][r]
                    row_es = tbl[e_len][s]
                    yl = [(j2, (row_es[j2] * df) << shift) for j2 in range(e_len + 1) if row_es[j2]]
                    if yl:
                        lst.append((e_len - s - r, yl))
                by_r.append(lst)
            return tuple(by_r)

        def build_big_p_from_tbl(tbl):
            out_regs = []
            for reg in (1, 2):
                lo_d = 13 if reg == 1 else 0
                hi_d = q if reg == 1 else 12
                by_r = []
                for r in range(hi_d + 1):
                    lst = []
                    for d_len in range(max(r, lo_d), hi_d + 1):
                        shift = 42 * (q - d_len)
                        row_d = tbl[d_len]
                        yl = [(j1 - r, (row_d[j1] * comb[j1][r]) << shift) for j1 in range(r, d_len + 1) if row_d[j1]]
                        if yl:
                            lst.append((d_len, yl))
                    by_r.append(lst)
                out_regs.append(by_r)
            return out_regs

        def build_big_t_from_tbl(tbl, s: int):
            out_regs = []
            for reg in (1, 2):
                lo_e = 0 if reg == 1 else 13
                max_eout = (q - 13) if reg == 1 else q
                max_r = (q - s) if reg == 1 else min(12, q - s)
                by_r = []
                for r in range(max_r + 1):
                    lst = []
                    hi_e = min(q, s + r + max_eout)
                    for e_len in range(max(s + r, lo_e), hi_e + 1):
                        shift = 42 * (q - e_len)
                        df = desc[e_len - s][r]
                        row_es = tbl[e_len][s]
                        yl = [(j2, (row_es[j2] * df) << shift) for j2 in range(e_len + 1) if row_es[j2]]
                        if yl:
                            lst.append((e_len - s - r, yl))
                    by_r.append(lst)
                out_regs.append(by_r)
            return out_regs

        short_p_cache = {}
        def get_short_p(d: int, mm: int, k_val: int):
            tbl = front_row[(d, mm, k_val, False)]
            key = id(tbl)
            if key not in short_p_cache:
                short_p_cache[key] = build_short_p_from_tbl(tbl)
            return short_p_cache[key]

        short_t_cache = {}
        def get_short_t(nl: int, v: int, s: int):
            if s > md_short:
                return ()
            tbl = back_row[(nl, v, False)]
            sig = tuple(tbl[e][s] for e in range(s, md_short + 1))
            if sig not in short_t_cache:
                short_t_cache[sig] = build_short_t_from_tbl(tbl, s)
            return short_t_cache[sig]

        big_p_cache = {}
        def get_big_p(d: int, mm: int, k_val: int):
            if q <= 12:
                return None
            tbl = front_row[(d, mm, k_val, True)]
            key = id(tbl)
            if key not in big_p_cache:
                big_p_cache[key] = build_big_p_from_tbl(tbl)
            return big_p_cache[key]

        big_t_cache = {}
        def get_big_t(nl: int, v: int, s: int):
            if q <= 12:
                return None
            tbl = back_row[(nl, v, True)]
            key = (id(tbl), s)
            if key not in big_t_cache:
                big_t_cache[key] = build_big_t_from_tbl(tbl, s)
            return big_t_cache[key]

        def to_ub_row(exact_row):
            out = []
            for y, val in exact_row:
                bl = val.bit_length()
                if bl > 56:
                    sh = bl - 56
                    out.append((y, sh, ((val - 1) >> sh) + 1))
                else:
                    out.append((y, 0, val))
            return tuple(out)

        def acc_convolve_row(row_p, p_by_r, t_idx_by_r, p: int):
            lim_r = min(len(p_by_r), len(t_idx_by_r))
            for r in range(lim_r):
                pl = p_by_r[r]
                t_entry = t_idx_by_r[r]
                if not pl or t_entry is None:
                    continue
                max_eo, t_arr = t_entry
                for d_len, pyl in pl:
                    if d_len > p:
                        break
                    max_y1 = pyl[-1][0]
                    eo0 = p - d_len
                    if eo0 <= max_eo:
                        te0 = t_arr[eo0]
                        if te0 is not None:
                            max_y2, tyl = te0
                            if max_y1 + max_y2 < qp1:
                                for y1, pv in pyl:
                                    for y2, tv in tyl:
                                        row_p[y1 + y2] += pv * tv
                            else:
                                for y1, pv in pyl:
                                    th = qp1 - y1
                                    for y2, tv in tyl:
                                        if y2 < th:
                                            row_p[y1 + y2] += pv * tv
                                        else:
                                            break
                    eo1 = eo0 - 1
                    if 0 <= eo1 <= max_eo:
                        te1 = t_arr[eo1]
                        if te1 is not None:
                            max_y2, tyl = te1
                            if max_y1 + max_y2 >= qp1:
                                for y1, pv in pyl:
                                    if y1 + max_y2 < qp1:
                                        continue
                                    th = qp1 - y1
                                    for y2, tv in tyl:
                                        if y2 >= th:
                                            row_p[y1 + y2 - qp1] += pv * tv

        t_index_cache = {}
        def get_t_indexed(t_by_r):
            key = id(t_by_r)
            if key not in t_index_cache:
                out = []
                for rl in t_by_r:
                    if not rl:
                        out.append(None)
                    else:
                        max_eo = rl[-1][0]
                        arr = [None] * (max_eo + 1)
                        for eo, tyl in rl:
                            arr[eo] = (tyl[-1][0], tyl)
                        out.append((max_eo, arr))
                t_index_cache[key] = tuple(out)
            return t_index_cache[key]

        empty_pair = ((), ())

        short_conv_cache = {}
        def get_short_cmenu_pair(sp, st, p: int):
            if not st:
                return empty_pair
            key = (id(sp), id(st), p)
            res = short_conv_cache.get(key)
            if res is None:
                row_p = [0] * qp1
                acc_convolve_row(row_p, sp, get_t_indexed(st), p)
                ex = tuple((y, val) for y, val in enumerate(row_p) if val)
                res = (ex, to_ub_row(ex)) if ex else empty_pair
                short_conv_cache[key] = res
            return res

        big_conv_cache = {}
        def get_big_cmenu_pair(bp, bt, p: int):
            if bp is None or bt is None:
                return empty_pair
            key = (id(bp), id(bt), p)
            res = big_conv_cache.get(key)
            if res is None:
                row_p = [0] * qp1
                acc_convolve_row(row_p, bp[0], get_t_indexed(bt[0]), p)
                acc_convolve_row(row_p, bp[1], get_t_indexed(bt[1]), p)
                ex = tuple((y, val) for y, val in enumerate(row_p) if val)
                res = (ex, to_ub_row(ex)) if ex else empty_pair
                big_conv_cache[key] = res
            return res

        dm_len = len(all_dm)
        dm_short_p = [[get_short_p(d, mm, k_val) for k_val in range(qp1)] for d, mm in all_dm]
        dm_big_p = [[get_big_p(d, mm, k_val) for k_val in range(qp1)] for d, mm in all_dm]

        k_short_groups = []
        k_big_groups = []
        for k_val in range(qp1):
            seen_s, u_sps, dm_to_spi = {}, [], []
            seen_b, u_bps, dm_to_bpi = {}, [], []
            for dmi in range(dm_len):
                sp = dm_short_p[dmi][k_val]
                if id(sp) not in seen_s:
                    seen_s[id(sp)] = len(u_sps)
                    u_sps.append(sp)
                dm_to_spi.append(seen_s[id(sp)])
                bp = dm_big_p[dmi][k_val]
                if id(bp) not in seen_b:
                    seen_b[id(bp)] = len(u_bps)
                    u_bps.append(bp)
                dm_to_bpi.append(seen_b[id(bp)])
            k_short_groups.append((u_sps, dm_to_spi))
            k_big_groups.append((u_bps, dm_to_bpi))

        max_nl = min(11, q)
        v_short_t = {}
        v_big_t = {}
        for v in range(16):
            for nl in range((max_nl + 1) if v in (4, 8) else 1):
                v_short_t[(nl, v)] = [get_short_t(nl, v, s) for s in range(qp1)]
                v_big_t[(nl, v)] = [get_big_t(nl, v, s) for s in range(qp1)]

        thermal_cache = {}
        def get_thermal(c: int, t_sl: int, n_sl: int, k_sl: int):
            hot = min(k_sl, t_sl)
            med = k_sl - hot
            low = natsub(n_sl, k_sl)
            key = (c, low, med, hot)
            if key not in thermal_cache:
                l_tot = low + med + hot
                base_nums = price_nums[c]
                cur = [base_nums[i] for i in range(min(len(base_nums) - 1, q + l_tot) + 1)]
                for _ in range(hot):
                    cur = [2048 * cur[i] + 8 * cur[i + 1] for i in range(len(cur) - 1)] or [0]
                for _ in range(med):
                    cur = [2048 * cur[i] + 4 * cur[i + 1] for i in range(len(cur) - 1)] or [0]
                for _ in range(low):
                    cur = [2048 * cur[i] + cur[i + 1] for i in range(len(cur) - 1)] or [0]
                if len(cur) < qp1:
                    cur = cur + [0] * (qp1 - len(cur))
                thermal_cache[key] = (cur[:qp1], l_tot)
            return thermal_cache[key]

        def to_w_hi(ws):
            out = []
            has_nz = False
            for v in ws:
                if v == 0:
                    out.append(None)
                else:
                    has_nz = True
                    bl = v.bit_length()
                    if bl > 56:
                        sh = bl - 56
                        out.append((sh, ((v - 1) >> sh) + 1))
                    else:
                        out.append((0, v))
            return out if has_nz else None

        w_therm_cache = {}
        def get_w_therm_pair(kj: int, c: int, t_sl: int, p: int, k_base: int):
            key = (kj, 6, 0, p, 0) if c >= 6 else (kj, c, t_sl, p, k_base)
            if key not in w_therm_cache:
                pf = fact[p]
                w_by_s = []
                w_hi_by_s = []
                if c >= 6:
                    for s in range(kj + 1):
                        w0 = (pf * desc[kj][s] * den0) << (11 * (q - s))
                        ws = [w0] + [0] * q
                        w_by_s.append(ws)
                        w_hi_by_s.append(to_w_hi(ws))
                else:
                    qc_p = q - c - p
                    for s in range(kj + 1):
                        n_sl = qc_p - s if qc_p > s else 0
                        k_sl = k_base - s if k_base > s else 0
                        t_vec, l_tot = get_thermal(c, t_sl, n_sl, k_sl)
                        mult = (pf * desc[kj][s]) << (11 * (q - s - l_tot))
                        ws = [tv * mult for tv in t_vec]
                        w_by_s.append(ws)
                        w_hi_by_s.append(to_w_hi(ws))
                w_therm_cache[key] = (w_by_s, w_hi_by_s)
            return w_therm_cache[key]

        def eval_short_dot(sp, st_list, w_by_s, kj_s: int, p: int) -> int:
            tot = 0
            for s in range(kj_s + 1):
                yp_list = get_short_cmenu_pair(sp, st_list[s], p)[0]
                if yp_list:
                    ws = w_by_s[s]
                    for y, coeff in yp_list:
                        tot += coeff * ws[y]
            return tot << short_extra_shift if short_extra_shift else tot

        def eval_big_dot(bp, bt_list, w_by_s, kj: int, p: int) -> int:
            tot = 0
            for s in range(kj + 1):
                yp_list = get_big_cmenu_pair(bp, bt_list[s], p)[0]
                if yp_list:
                    ws = w_by_s[s]
                    for y, coeff in yp_list:
                        tot += coeff * ws[y]
            return tot

        def eval_ub_rows(ub_by_s, w_hi_by_s, lim_s: int) -> int:
            tot = 0
            for s in range(lim_s + 1):
                wh = w_hi_by_s[s]
                if wh is None:
                    continue
                ub_row = ub_by_s[s]
                if ub_row:
                    for y, sh_c, c_hi in ub_row:
                        why = wh[y]
                        if why is not None:
                            tot += (c_hi * why[1]) << (sh_c + why[0])
            return tot

        def build_env_ub_list(ex_rows_list, lim_s: int):
            out_s = []
            for s in range(lim_s + 1):
                mx_y = [0] * qp1
                any_nz = False
                for t_rows in ex_rows_list:
                    for y, val in t_rows[s]:
                        if val > mx_y[y]:
                            mx_y[y] = val
                            any_nz = True
                if not any_nz:
                    out_s.append(())
                else:
                    ex = tuple((y, val) for y, val in enumerate(mx_y) if val)
                    out_s.append(to_ub_row(ex))
            return out_s

        def make_target_grid(nv_targets):
            u_st, u_st_lists, nv_to_sti = {}, [], []
            u_bt, u_bt_lists, nv_to_bti = {}, [], []
            for nl, v in nv_targets:
                sid = id(back_row[(nl, v, False)])
                if sid not in u_st:
                    u_st[sid] = len(u_st_lists)
                    u_st_lists.append(v_short_t[(nl, v)])
                nv_to_sti.append(u_st[sid])
                if q >= 13:
                    bid = id(back_row[(nl, v, True)])
                    if bid not in u_bt:
                        u_bt[bid] = len(u_bt_lists)
                        u_bt_lists.append(v_big_t[(nl, v)])
                    nv_to_bti.append(u_bt[bid])

            n_st = len(u_st_lists)
            n_bt = len(u_bt_lists)
            use_env = n_st > 2
            sti_last = n_st - 1
            bti_last = n_bt - 1

            per_kp = [[None] * qp1 for _ in range(qp1)]
            per_k_quads = [None] * qp1

            def get_quads(k_val: int):
                qd = per_k_quads[k_val]
                if qd is not None:
                    return qd
                _, dm_to_spi = k_short_groups[k_val]
                _, dm_to_bpi = k_big_groups[k_val]
                quads, last_quads, other_quads = [], [], []
                seen_q = set()
                for dmi in range(dm_len):
                    spi = dm_to_spi[dmi]
                    bpi = dm_to_bpi[dmi] if q >= 13 else 0
                    for nvi in range(len(nv_targets)):
                        sti = nv_to_sti[nvi]
                        bti = nv_to_bti[nvi] if q >= 13 else 0
                        quad = (spi, sti, bpi, bti)
                        if quad not in seen_q:
                            seen_q.add(quad)
                            quads.append(quad)
                            if sti == sti_last and (q < 13 or bti == bti_last):
                                last_quads.append(quad)
                            else:
                                other_quads.append(quad)
                qd = (quads, last_quads, other_quads)
                per_k_quads[k_val] = qd
                return qd

            def get_kp_data(k_val: int, p: int):
                kpd = per_kp[k_val][p]
                if kpd is not None:
                    return kpd
                u_sps, _ = k_short_groups[k_val]
                u_bps, _ = k_big_groups[k_val]
                ks = min(k_val, md_short)

                if p <= 25:
                    s_ub_grid = [
                        [[get_short_cmenu_pair(sp, st_list[s], p)[1] for s in range(ks + 1)] for st_list in u_st_lists]
                        for sp in u_sps
                    ]
                    if use_env and sti_last > 0:
                        s_env_other = [
                            build_env_ub_list(
                                [[get_short_cmenu_pair(sp, u_st_lists[sti][s], p)[0] for s in range(ks + 1)] for sti in range(sti_last)],
                                ks,
                            )
                            for sp in u_sps
                        ]
                    else:
                        s_env_other = None
                else:
                    s_ub_grid = None
                    s_env_other = None

                if q >= 13:
                    b_ub_grid = [
                        [[get_big_cmenu_pair(bp, bt_list[s], p)[1] for s in range(k_val + 1)] for bt_list in u_bt_lists]
                        for bp in u_bps
                    ]
                    if use_env and bti_last > 0:
                        b_env_other = [
                            build_env_ub_list(
                                [[get_big_cmenu_pair(bp, u_bt_lists[bti][s], p)[0] for s in range(k_val + 1)] for bti in range(bti_last)],
                                k_val,
                            )
                            for bp in u_bps
                        ]
                    else:
                        b_env_other = None
                else:
                    b_ub_grid = None
                    b_env_other = None

                kpd = (u_sps, u_bps, s_ub_grid, s_env_other, b_ub_grid, b_env_other, [None], {})
                per_kp[k_val][p] = kpd
                return kpd

            return (u_st_lists, u_bt_lists, use_env, sti_last, bti_last, get_quads, get_kp_data)

        def eval_grid(grid, k_val: int, kj: int, p: int, w_pair) -> int:
            w_by_s, w_hi_by_s = w_pair
            u_st_lists, u_bt_lists, use_env, sti_last, bti_last, get_quads, get_kp_data = grid
            u_sps, u_bps, s_ub_grid, s_env_other, b_ub_grid, b_env_other, hint_box, hint_dict = get_kp_data(k_val, p)
            quads, last_quads, other_quads = get_quads(k_val)

            n_st = len(u_st_lists)
            n_bt = len(u_bt_lists)
            kj_s = min(kj, md_short)

            if p > 25:
                if q < 13:
                    return 0
                if hint_box[0] is not None:
                    (bpi0, bti0), b_other_env = hint_box[0]
                    best0 = eval_big_dot(u_bps[bpi0], u_bt_lists[bti0], w_by_s, kj, p)
                    if b_other_env is None or eval_ub_rows(b_other_env, w_hi_by_s, kj) <= best0:
                        return best0
                big_ubs = [
                    [eval_ub_rows(b_ub_grid[bpi][bti], w_hi_by_s, kj) for bti in range(n_bt)]
                    for bpi in range(len(u_bps))
                ]
                best_ub, best_bpi, best_bti = -1, 0, 0
                for bpi, row_ub in enumerate(big_ubs):
                    for bti, ub in enumerate(row_ub):
                        if ub > best_ub:
                            best_ub, best_bpi, best_bti = ub, bpi, bti
                if best_ub <= 0:
                    return 0
                best = eval_big_dot(u_bps[best_bpi], u_bt_lists[best_bti], w_by_s, kj, p)
                assert best_ub >= best
                win_bp = (best_bpi, best_bti)
                for bpi, row_ub in enumerate(big_ubs):
                    for bti, ub in enumerate(row_ub):
                        if ub > best and (bpi != best_bpi or bti != best_bti):
                            val = eval_big_dot(u_bps[bpi], u_bt_lists[bti], w_by_s, kj, p)
                            assert ub >= val
                            if val > best:
                                best = val
                                win_bp = (bpi, bti)
                if win_bp not in hint_dict:
                    other_bp = [(bpi, bti) for bpi in range(len(u_bps)) for bti in range(n_bt) if (bpi, bti) != win_bp]
                    b_oe = build_env_ub_list(
                        [[get_big_cmenu_pair(u_bps[bpi], u_bt_lists[bti][s], p)[0] for s in range(k_val + 1)] for bpi, bti in other_bp],
                        k_val,
                    ) if other_bp else None
                    hint_dict[win_bp] = (win_bp, b_oe)
                hint_box[0] = hint_dict[win_bp]
                return best

            # Certified 3-envelope winner-hint check for q >= 13, p <= 25:
            # verifies exact(q_star) >= UB(all other quads) before falling back.
            if q >= 13 and hint_box[0] is not None:
                q_star, s_same_env, s_other_env, b_other_env = hint_box[0]
                spi0, sti0, bpi0, bti0 = q_star
                sv0 = eval_short_dot(u_sps[spi0], u_st_lists[sti0], w_by_s, kj_s, p)
                bv0 = eval_big_dot(u_bps[bpi0], u_bt_lists[bti0], w_by_s, kj, p)
                best0 = sv0 + bv0
                ok_same = True
                if s_same_env is not None:
                    if (eval_ub_rows(s_same_env, w_hi_by_s, kj_s) << short_extra_shift) > sv0:
                        ok_same = False
                if ok_same:
                    if b_other_env is None:
                        return best0
                    ub_b_oth = eval_ub_rows(b_other_env, w_hi_by_s, kj)
                    if ub_b_oth <= best0:
                        ub_s_oth = (eval_ub_rows(s_other_env, w_hi_by_s, kj_s) << short_extra_shift) if s_other_env is not None else 0
                        if ub_s_oth + ub_b_oth <= best0:
                            return best0

            short_ubs = [[None] * n_st for _ in range(len(u_sps))]
            short_exact = [[None] * n_st for _ in range(len(u_sps))]
            def get_s_ub(spi, sti):
                v = short_ubs[spi][sti]
                if v is None:
                    v = eval_ub_rows(s_ub_grid[spi][sti], w_hi_by_s, kj_s) << short_extra_shift
                    short_ubs[spi][sti] = v
                return v

            def get_s_exact(spi, sti):
                sv = short_exact[spi][sti]
                if sv is None:
                    sv = eval_short_dot(u_sps[spi], u_st_lists[sti], w_by_s, kj_s, p)
                    assert get_s_ub(spi, sti) >= sv
                    short_exact[spi][sti] = sv
                return sv

            if q < 13:
                if use_env and last_quads:
                    best_ub, best_spi = -1, 0
                    for spi in range(len(u_sps)):
                        ub = get_s_ub(spi, sti_last)
                        if ub > best_ub:
                            best_ub, best_spi = ub, spi
                    best = get_s_exact(best_spi, sti_last) if best_ub > 0 else 0
                    for spi in range(len(u_sps)):
                        if spi != best_spi and get_s_ub(spi, sti_last) > best:
                            val = get_s_exact(spi, sti_last)
                            if val > best:
                                best = val
                    if s_env_other is not None:
                        for spi in range(len(u_sps)):
                            env_ub = eval_ub_rows(s_env_other[spi], w_hi_by_s, kj_s) << short_extra_shift
                            if env_ub > best:
                                for sti in range(sti_last):
                                    if get_s_ub(spi, sti) > best:
                                        val = get_s_exact(spi, sti)
                                        if val > best:
                                            best = val
                    return best

                best_ub, best_spi, best_sti = -1, 0, 0
                for spi in range(len(u_sps)):
                    for sti in range(n_st):
                        ub = get_s_ub(spi, sti)
                        if ub > best_ub:
                            best_ub, best_spi, best_sti = ub, spi, sti
                if best_ub <= 0:
                    return 0
                best = get_s_exact(best_spi, best_sti)
                for spi in range(len(u_sps)):
                    for sti in range(n_st):
                        if (spi != best_spi or sti != best_sti) and get_s_ub(spi, sti) > best:
                            val = get_s_exact(spi, sti)
                            if val > best:
                                best = val
                return best

            big_ubs = [[None] * n_bt for _ in range(len(u_bps))]
            big_exact = [[None] * n_bt for _ in range(len(u_bps))]
            def get_b_ub(bpi, bti):
                v = big_ubs[bpi][bti]
                if v is None:
                    v = eval_ub_rows(b_ub_grid[bpi][bti], w_hi_by_s, kj)
                    big_ubs[bpi][bti] = v
                return v

            def get_b_exact(bpi, bti):
                bv = big_exact[bpi][bti]
                if bv is None:
                    bv = eval_big_dot(u_bps[bpi], u_bt_lists[bti], w_by_s, kj, p)
                    assert get_b_ub(bpi, bti) >= bv
                    big_exact[bpi][bti] = bv
                return bv

            def register_hint(win_q):
                if win_q not in hint_dict:
                    ks = min(k_val, md_short)
                    spi_w, sti_w, bpi_w, bti_w = win_q
                    same_st = sorted({(sq[0], sq[1]) for sq in quads if (sq[2], sq[3]) == (bpi_w, bti_w) and (sq[0], sq[1]) != (spi_w, sti_w)})
                    s_same_e = build_env_ub_list(
                        [[get_short_cmenu_pair(u_sps[si], u_st_lists[ti][s], p)[0] for s in range(ks + 1)] for si, ti in same_st],
                        ks,
                    ) if same_st else None
                    oth_bt = sorted({(sq[2], sq[3]) for sq in quads if (sq[2], sq[3]) != (bpi_w, bti_w)})
                    if oth_bt:
                        oth_st = sorted({(sq[0], sq[1]) for sq in quads if (sq[2], sq[3]) != (bpi_w, bti_w)})
                        s_oth_e = build_env_ub_list(
                            [[get_short_cmenu_pair(u_sps[si], u_st_lists[ti][s], p)[0] for s in range(ks + 1)] for si, ti in oth_st],
                            ks,
                        )
                        b_oth_e = build_env_ub_list(
                            [[get_big_cmenu_pair(u_bps[bi], u_bt_lists[ti][s], p)[0] for s in range(k_val + 1)] for bi, ti in oth_bt],
                            k_val,
                        )
                    else:
                        s_oth_e = None
                        b_oth_e = None
                    hint_dict[win_q] = (win_q, s_same_e, s_oth_e, b_oth_e)
                hint_box[0] = hint_dict[win_q]

            if use_env and last_quads:
                best_ub, best_q = -1, last_quads[0]
                for quad in last_quads:
                    ub = get_s_ub(quad[0], quad[1]) + get_b_ub(quad[2], quad[3])
                    if ub > best_ub:
                        best_ub, best_q = ub, quad
                best = 0
                win_q = best_q
                if best_ub > 0:
                    get_b_exact(best_q[2], best_q[3])
                    best_ub2 = -1
                    for quad in last_quads:
                        bb = big_exact[quad[2]][quad[3]]
                        if bb is None:
                            bb = get_b_ub(quad[2], quad[3])
                        ub = get_s_ub(quad[0], quad[1]) + bb
                        if ub > best_ub2:
                            best_ub2, best_q = ub, quad
                    if best_ub2 > 0:
                        best = get_s_exact(best_q[0], best_q[1]) + get_b_exact(best_q[2], best_q[3])
                        win_q = best_q
                        for spi, sti, bpi, bti in last_quads:
                            sb = short_exact[spi][sti] if short_exact[spi][sti] is not None else get_s_ub(spi, sti)
                            bb = big_exact[bpi][bti] if big_exact[bpi][bti] is not None else get_b_ub(bpi, bti)
                            if sb + bb > best:
                                bv = get_b_exact(bpi, bti)
                                if sb + bv > best:
                                    val = get_s_exact(spi, sti) + bv
                                    if val > best:
                                        best = val
                                        win_q = (spi, sti, bpi, bti)

                s_env_vals = [
                    (eval_ub_rows(s_env_other[spi], w_hi_by_s, kj_s) << short_extra_shift) if s_env_other is not None else 0
                    for spi in range(len(u_sps))
                ]
                b_env_vals = [
                    eval_ub_rows(b_env_other[bpi], w_hi_by_s, kj) if b_env_other is not None else 0
                    for bpi in range(len(u_bps))
                ]
                for spi, sti, bpi, bti in other_quads:
                    sb_env = get_s_ub(spi, sti_last) if sti == sti_last else s_env_vals[spi]
                    bb_env = (big_exact[bpi][bti_last] if big_exact[bpi][bti_last] is not None else get_b_ub(bpi, bti_last)) if bti == bti_last else b_env_vals[bpi]
                    if sb_env + bb_env > best:
                        sb = short_exact[spi][sti] if short_exact[spi][sti] is not None else get_s_ub(spi, sti)
                        bb = big_exact[bpi][bti] if big_exact[bpi][bti] is not None else get_b_ub(bpi, bti)
                        if sb + bb > best:
                            bv = get_b_exact(bpi, bti)
                            if sb + bv > best:
                                val = get_s_exact(spi, sti) + bv
                                if val > best:
                                    best = val
                                    win_q = (spi, sti, bpi, bti)
                if best > 0:
                    register_hint(win_q)
                return best

            best_ub, best_quad = -1, quads[0]
            for quad in quads:
                ub = get_s_ub(quad[0], quad[1]) + get_b_ub(quad[2], quad[3])
                if ub > best_ub:
                    best_ub, best_quad = ub, quad
            if best_ub <= 0:
                return 0
            get_b_exact(best_quad[2], best_quad[3])
            best_ub2 = -1
            for quad in quads:
                bb = big_exact[quad[2]][quad[3]]
                if bb is None:
                    bb = get_b_ub(quad[2], quad[3])
                ub = get_s_ub(quad[0], quad[1]) + bb
                if ub > best_ub2:
                    best_ub2, best_quad = ub, quad
            if best_ub2 <= 0:
                return 0
            best = get_s_exact(best_quad[0], best_quad[1]) + get_b_exact(best_quad[2], best_quad[3])
            win_q = best_quad
            for spi, sti, bpi, bti in quads:
                sb = short_exact[spi][sti] if short_exact[spi][sti] is not None else get_s_ub(spi, sti)
                bb = big_exact[bpi][bti] if big_exact[bpi][bti] is not None else get_b_ub(bpi, bti)
                if sb + bb > best:
                    bv = get_b_exact(bpi, bti)
                    if sb + bv > best:
                        val = get_s_exact(spi, sti) + bv
                        if val > best:
                            best = val
                            win_q = (spi, sti, bpi, bti)
            if best > 0:
                register_hint(win_q)
            return best

        grid_empty = make_target_grid([(0, 0)])
        grid_noniso = make_target_grid([(0, v) for v in range(1, 16) if v not in (4, 8)])
        grid_iso = {nl_i: make_target_grid([(nl_i, 4), (nl_i, 8)]) for nl_i in range(max_nl + 1)}

        rp_empty_cache = {}
        def get_rp_empty(k_val: int, kj: int, c: int, t_sl: int, p: int, k_base: int) -> int:
            key = (k_val, kj, 6, p) if c >= 6 else (k_val, kj, c, t_sl, p, k_base)
            if key not in rp_empty_cache:
                rp_empty_cache[key] = eval_grid(grid_empty, k_val, kj, p, get_w_therm_pair(kj, c, t_sl, p, k_base))
            return rp_empty_cache[key]

        rp_noniso_cache = {}
        def get_rp_noniso(k_val: int, kj: int, c: int, t_sl: int, p: int, k_base: int) -> int:
            key = (k_val, kj, 6, p) if c >= 6 else (k_val, kj, c, t_sl, p, k_base)
            if key not in rp_noniso_cache:
                rp_noniso_cache[key] = eval_grid(grid_noniso, k_val, kj, p, get_w_therm_pair(kj, c, t_sl, p, k_base))
            return rp_noniso_cache[key]

        rp_iso_cache = {}
        def get_rp_iso(k_val: int, kj: int, nl_iso: int, c: int, t_sl: int, p: int, k_base: int) -> int:
            key = (k_val, kj, nl_iso, 6, p) if c >= 6 else (k_val, kj, nl_iso, c, t_sl, p, k_base)
            if key not in rp_iso_cache:
                rp_iso_cache[key] = eval_grid(grid_iso[nl_iso], k_val, kj, p, get_w_therm_pair(kj, c, t_sl, p, k_base))
            return rp_iso_cache[key]

        d8_nonempty = [
            [[sum(d8_peak[v][j][b][c] for v in range(1, 16)) for c in range(j + b + 1)] for b in range(min(25, 28 - j) + 1)]
            for j in range(29)
        ]
        a7_sum_all = [
            [[sum(a7_peak[mm][k][n][j] for _, mm in all_dm) for j in range(k + n + 1)] for n in range(min(25, 28 - k) + 1)]
            for k in range(29)
        ]

        collapsed_states = {}
        for (lit, one, two, three, m1, m2, m3), w_s in st_ints.items():
            if w_s:
                ckey = (lit, one, two + three, m1, m2 + m3)
                collapsed_states[ckey] = collapsed_states.get(ckey, 0) + w_s

        w1 = {}
        for (k_lit, i_one, g23, m1, m23), w_state in collapsed_states.items():
            n_rem = q - k_lit - i_one
            for r in range(n_rem + 1):
                pr = get_picks(n_rem, g23, m23, r)
                if pr:
                    key = (k_lit, i_one, m1, r)
                    w1[key] = w1.get(key, 0) + w_state * pr

        w2 = {}
        for (k_lit, i_one, m1, r), wt in w1.items():
            for a in range(i_one + 1):
                pa = get_picks(i_one, i_one, m1, a)
                if pa:
                    key = (k_lit, r, a, i_one - a)
                    w2[key] = w2.get(key, 0) + wt * pa

        w3 = {}
        for (k_lit, r, a, l_rec), wt in w2.items():
            for n in range(min(25, r) + 1):
                key = (k_lit, n, r - n + a, l_rec)
                w3[key] = w3.get(key, 0) + wt * comb[r][n]

        major_weights = {}
        minor_kn_rna = {}
        w3_by_k_rna_l_major = {}
        for (k_lit, n, rna, l_rec), wt in w3.items():
            k_val = k_lit + n
            a_sum_kn = a7_sum_all[k_lit][n]
            if k_val >= 5:
                for j in range(k_val + 1):
                    asj = a_sum_kn[j]
                    if asj:
                        mkey = (k_val, j, rna, l_rec)
                        w3_by_k_rna_l_major[mkey] = w3_by_k_rna_l_major.get(mkey, 0) + wt * asj
            else:
                minor_kn_rna[(k_lit, n, rna, l_rec)] = wt

        for (k_val, j, rna, l_rec), wt_j in w3_by_k_rna_l_major.items():
            for b in range(min(25, rna) + 1):
                p_deg = rna - b
                mult_b = comb[rna][b] << (11 * (q - p_deg))
                key = (k_val, j, b, p_deg, l_rec)
                major_weights[key] = major_weights.get(key, 0) + wt_j * mult_b

        minor_s_by_cell = {}
        minor_b_w0 = {}
        for (k_lit, n, rna, l_rec), wt in minor_kn_rna.items():
            k_val = k_lit + n
            a_sum_kn = a7_sum_all[k_lit][n]
            _, dm_to_bpi = k_big_groups[k_val]
            for j in range(k_val + 1):
                for b in range(max(0, 6 - j), min(25, rna) + 1):
                    asj = a_sum_kn[j]
                    if asj:
                        p_deg = rna - b
                        wt_b = wt * (comb[rna][b] << (11 * (q - p_deg)))
                        mkey = (k_val, j, b, p_deg, l_rec)
                        major_weights[mkey] = major_weights.get(mkey, 0) + wt_b * asj
                max_b_min = min(5 - j, rna)
                if max_b_min >= 0:
                    for b in range(max_b_min + 1):
                        p_deg = rna - b
                        if p_deg <= 25:
                            wt_b = wt * (comb[rna][b] << (11 * (q - p_deg)))
                            h = j + b
                            kbl = k_val + b + l_rec
                            for c in range(h + 1):
                                k_base = kbl - c if kbl > c else 0
                                ckey = (k_lit, n, j, b, c, p_deg)
                                kb_map = minor_s_by_cell.get(ckey)
                                if kb_map is None:
                                    minor_s_by_cell[ckey] = {k_base: wt_b}
                                else:
                                    kb_map[k_base] = kb_map.get(k_base, 0) + wt_b
                    if q >= 13:
                        for dmi, (_, m_i) in enumerate(all_dm):
                            adm = a7_peak[m_i][k_lit][n][j]
                            if adm:
                                bkey = (k_val, dm_to_bpi[dmi], j, rna, l_rec)
                                minor_b_w0[bkey] = minor_b_w0.get(bkey, 0) + wt * adm

        total_num = 0
        for (k_val, j, b, p, l), wt_maj in major_weights.items():
            h = j + b
            limit = h if h <= 5 else min(q, 10 if h <= 10 else h)
            nl_iso = min(11, limit)
            kj = k_val - j
            kbl = k_val + b + l
            d0_jb = d8_peak[0][j][b]
            dne_jb = d8_nonempty[j][b]
            c_sum = 0
            for c in range(h + 1):
                d0, dne = d0_jb[c], dne_jb[c]
                t_sl = h - c
                k_base = kbl - c if kbl > c else 0
                if d0:
                    c_sum += d0 * get_rp_empty(k_val, kj, c, t_sl, p, k_base)
                if dne:
                    c_sum += dne * max(
                        get_rp_noniso(k_val, kj, c, t_sl, p, k_base),
                        get_rp_iso(k_val, kj, nl_iso, c, t_sl, p, k_base),
                    )
            total_num += wt_maj * c_sum

        if minor_s_by_cell:
            minor_p_s_cache = {}
            def get_minor_p_s(k_lit: int, n: int, j: int):
                key = (k_lit, n, j)
                if key not in minor_p_s_cache:
                    k_val = k_lit + n
                    tbl_s = [[0] * (d_len + 1) for d_len in range(md_short + 1)]
                    for d_i, m_i in all_dm:
                        adm = a7_peak[m_i][k_lit][n][j]
                        if adm:
                            fr_s = front_row[(d_i, m_i, k_val, False)]
                            for d_len in range(md_short + 1):
                                dst, src = tbl_s[d_len], fr_s[d_len]
                                for j1 in range(d_len + 1):
                                    if src[j1]:
                                        dst[j1] += adm * src[j1]
                    minor_p_s_cache[key] = build_short_p_from_tbl(tbl_s)
                return minor_p_s_cache[key]

            minor_t_s_cache = {}
            max_minor_s = min(4, q)
            def get_minor_t_s(j: int, b: int, c: int):
                key = (j, b, c)
                if key not in minor_t_s_cache:
                    h = j + b
                    tbl_s = [[[0] * (e_len + 1) for _ in range(e_len + 1)] for e_len in range(md_short + 1)]
                    for v_i in range(16):
                        dv = d8_peak[v_i][j][b][c]
                        if dv:
                            nl = h if v_i in (4, 8) else 0
                            br_s = back_row[(nl, v_i, False)]
                            for e_len in range(md_short + 1):
                                for s in range(min(max_minor_s, e_len) + 1):
                                    dst, src = tbl_s[e_len][s], br_s[e_len][s]
                                    for j2 in range(e_len + 1):
                                        if src[j2]:
                                            dst[j2] += dv * src[j2]
                    minor_t_s_cache[key] = [
                        build_short_t_from_tbl(tbl_s, s) if s <= max_minor_s else ()
                        for s in range(qp1)
                    ]
                return minor_t_s_cache[key]

            for (k_lit, n, j, b, c, p_deg), kb_map in minor_s_by_cell.items():
                kj = k_lit + n - j
                kj_s = min(kj, md_short)
                t_sl = j + b - c
                mp_s = get_minor_p_s(k_lit, n, j)
                mt_s = get_minor_t_s(j, b, c)
                cell_acc = 0
                for k_base, wt_kb in kb_map.items():
                    w_by_s, _ = get_w_therm_pair(kj, c, t_sl, p_deg, k_base)
                    val = eval_short_dot(mp_s, mt_s, w_by_s, kj_s, p_deg)
                    if val:
                        cell_acc += wt_kb * val
                total_num += cell_acc

        if q >= 13 and minor_b_w0:
            b_tid_to_list = {}
            minor_back_b_by_jbc = {}
            for j in range(5):
                for b in range(6 - j):
                    h = j + b
                    for c in range(h + 1):
                        b_acc = {}
                        for v_i in range(16):
                            dv = d8_peak[v_i][j][b][c]
                            if dv:
                                nl = h if v_i in (4, 8) else 0
                                btid = id(back_row[(nl, v_i, True)])
                                if btid not in b_tid_to_list:
                                    b_tid_to_list[btid] = v_big_t[(nl, v_i)]
                                b_acc[btid] = b_acc.get(btid, 0) + dv
                        minor_back_b_by_jbc[(j, b, c)] = list(b_acc.items())

            minor_b_by_cell = {}
            for (k_val, bpi, j, rna, l_rec), wt0 in minor_b_w0.items():
                kj = k_val - j
                for b in range(min(5 - j, rna) + 1):
                    p_deg = rna - b
                    wt_b = wt0 * (comb[rna][b] << (11 * (q - p_deg)))
                    h = j + b
                    kbl = k_val + b + l_rec
                    for c in range(h + 1):
                        t_sl = h - c
                        k_base = kbl - c if kbl > c else 0
                        for btid, dv_sum in minor_back_b_by_jbc[(j, b, c)]:
                            ckey = (k_val, bpi, btid, kj, c, t_sl, p_deg)
                            kb_map = minor_b_by_cell.get(ckey)
                            w_add = wt_b * dv_sum
                            if kb_map is None:
                                minor_b_by_cell[ckey] = {k_base: w_add}
                            else:
                                kb_map[k_base] = kb_map.get(k_base, 0) + w_add

            minor_b_dot_cache = {}
            for (k_val, bpi, btid, kj, c, t_sl, p_deg), kb_map in minor_b_by_cell.items():
                bp = k_big_groups[k_val][0][bpi]
                bp_id = id(bp)
                bt_list = b_tid_to_list[btid]
                cell_acc = 0
                for k_base, wt_kb in kb_map.items():
                    dkey = (bp_id, btid, kj, c, t_sl, p_deg, k_base)
                    val = minor_b_dot_cache.get(dkey)
                    if val is None:
                        w_by_s, _ = get_w_therm_pair(kj, c, t_sl, p_deg, k_base)
                        val = eval_big_dot(bp, bt_list, w_by_s, kj, p_deg)
                        minor_b_dot_cache[dkey] = val
                    if val:
                        cell_acc += wt_kb * val
                total_num += cell_acc

        resp_den = (1 << (95 * q)) * den0
        pg_den = (UNIT_500 ** 2) * resp_den * (1 << (11 * q))
        ans = Fraction(total_num, den * pg_den)
        cap_val = Fraction(PAIR_TICKS[t_idx], 10 ** 6)
        slack = cap_val - ans
        ok = ans <= cap_val
        print(
            f"t={t_idx:2d} (q={q:2d}) | commonPairRow*1e6={fmt_dec(ans * 10**6, 6):>16s} | "
            f"pairCap*1e6={PAIR_TICKS[t_idx]:>9d} | slack*1e6={fmt_dec(slack * 10**6, 6):>14s} | "
            f"{'PASS' if ok else 'FAIL'} [{time.time()-t0:.2f}s]",
            flush=True,
        )
        return ans

    return eval_common_pair_row


def main() -> int:
    t_min = int(sys.argv[1]) if len(sys.argv) >= 2 else 2
    t_max = int(sys.argv[2]) if len(sys.argv) >= 3 else 27
    assert 2 <= t_min <= t_max <= 27, f"Expected 2 <= t_min <= t_max <= 27, got {t_min}..{t_max}"

    t_start = time.time()
    ev = build_evaluator()
    failures = []
    tot_row = Fraction(0)
    tot_cap = Fraction(0)
    for t in range(t_min, t_max + 1):
        row = ev(t)
        cap = Fraction(PAIR_TICKS[t], 10 ** 6)
        tot_row += row
        tot_cap += cap
        if not (row <= cap):
            failures.append(t)

    print("-" * 96)
    print(f"Checked t = {t_min}..{t_max} (loads q = {t_min+1}..{t_max+1}) in {time.time()-t_start:.2f}s")
    print(f"Sum commonPairRow * 10^6 = {fmt_dec(tot_row * 10**6, 6)}")
    print(f"Sum pairCap       * 10^6 = {sum(PAIR_TICKS[t_min:t_max+1])}")
    print(f"Sum slack         * 10^6 = {fmt_dec((tot_cap - tot_row) * 10**6, 6)}")
    if failures:
        print(f"VERDICT: FAIL at t = {failures}")
        return 1
    print("VERDICT: PASS (commonPairRow t <= pairCap t holds in Q for every checked t)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
