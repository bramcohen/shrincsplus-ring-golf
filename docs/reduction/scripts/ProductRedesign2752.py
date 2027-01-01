"""Exact source-driven replay of ProductRedesign2752 across all 33 chosen Product cells.

Parses every input directly from Lean source files in src/ (zero generator-cached tables):
- SharedEBank (234 groups, 5,138 edges) from src/Uniform2752FinalPProductEBankDefs.lean;
- Guard moments/histograms and gBankQ9..27 structure from src/Uniform2752FinalPProductCellCommon.lean
  and src/Uniform2752FinalPProductGBankQ*Defs.lean;
- Per-cell rawRad, quota, and scalar0 from src/Uniform2752FinalPProductCell*Defs.lean;
- Per-cell valT literals from src/Uniform2752FinalPProductScalarCellsA..E.lean;
- Terminal ChainGuard.raw/seed parameters from src/Alias29GuardNumbers.lean;
- Survivor coefficients fullLow from src/Alias29Alphabet.lean and kt0..5 structure from
  src/Uniform2752FinalPProductFullLowDefs.lean;
- Target readouts tgt33 (99 exact rationals) from src/Uniform2752ColumnsTargets.lean.

Exercises and asserts exactness for every sub-cut (Part 0, C1a, C1b incl. fastRank, C1c incl.
sentinel-guarded rounded banks and < 2^76 guard top, C1d incl. W_rev and non-cached (k,x+y,h,w)
offer/guard comparisons across every supported state, and C1e incl. selDiag, shared 8-rate cMatBank,
and exact stack/radii equality against all 33 literal valT, scalar0, and rawRad tables).
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]

CHOSEN_33 = tuple(
    sorted([(q, 16) for q in range(9, 28)] + [(q, 32) for q in range(12, 26)])
)
UNCHOSEN_7 = ((6, 16), (7, 16), (8, 16), (9, 32), (10, 32), (11, 32), (26, 32))
SHARED_LOADS_14 = tuple(range(12, 26))
CHOSEN_LOADS_19 = tuple(range(9, 28))

R144 = 1 << 144
SLOT_MASK = R144 - 1
PANEL_ONES = sum(1 << (144 * i) for i in range(48))
PANEL_MASK = (1 << (144 * 48)) - 1
OUT_PANEL_MASK = ((1 << 76) - 1) * PANEL_ONES
PAD_LO_ONES = sum(1 << (144 * i) for i in range(4))
PAD_HI_ONES = sum(1 << (144 * i) for i in range(20))
ROUND_68 = ((1 << 68) - 1) * PANEL_ONES

SHAPES_META = (
    ("top", 255, 4),
    ("second", 255, 3),
    ("second", 255, 2),
    ("second", 255, 1),
    ("middle", 1445, 0),
    ("last", 2025, 0),
)
ALPHABETS = (255, 255, 255, 255, 1445, 2025)


def ceil_div(a, b):
    return (a + b - 1) // b


def pad_panel_72(top, panel):
    hi = (panel >> (144 * 47)) & SLOT_MASK
    return (panel << (144 * 4)) + PAD_LO_ONES * top + ((PAD_HI_ONES * hi) << (144 * 52))


def shape_of(u, j):
    if j == 0:
        return 0
    if j == 1:
        return 1 if u == 16 else 2
    if j <= 7:
        return 4
    return 5


def scalar_shape_of(u, b):
    if b >= 8:
        return 5
    if b == 0:
        skip = 4
    elif b == 1:
        skip = 3 if u == 16 else (2 if u == 32 else 1)
    else:
        skip = 0
    return 4 - skip


def alpha_of(u, j):
    if j == 0:
        return (0, 1)
    if j <= 2:
        return (u, u - 1)
    if j == 3:
        return (2 * (u - 1) + 1, 2 * (u - 1))
    if j == 4:
        return (32 * (u - 1) + 1, 32 * (u - 1))
    return (1, 1)


def scalar_rate_of(u, b):
    if b == 0:
        return (0, u - 1)
    if b <= 2:
        return (u, u - 1)
    if b == 3:
        return (2 * u - 1, 2 * (u - 1))
    if b == 4:
        return (32 * u - 31, 32 * (u - 1))
    return (1, 1)


CHOOSE_SMALL_TABLE = {
    (d, m): comb(m + d, d) for d in (2, 3, 4, 5) for m in range(10)
}


def choose_small(d, m):
    if (d, m) in CHOOSE_SMALL_TABLE:
        return CHOOSE_SMALL_TABLE[d, m]
    return comb(m + d, d)


def skip_fast(d, n, a):
    return choose_small(d, n) - choose_small(d, max(0, n - a))


def fast_rank(n, s):
    k, x, y, h, w = s
    return (
        skip_fast(5, n, k)
        + skip_fast(4, max(0, n - k), x)
        + skip_fast(3, max(0, n - k - x), y)
        + skip_fast(2, max(0, n - k - x - y), h)
        + w
    )


def mix_rank(n, s):
    k, x, y, h, w = s
    n1 = max(0, n - k)
    n2 = max(0, n1 - x)
    n3 = max(0, n2 - y)
    return (
        (comb(n + 5, 5) - comb(n1 + 5, 5))
        + (comb(n1 + 4, 4) - comb(n2 + 4, 4))
        + (comb(n2 + 3, 3) - comb(n3 + 3, 3))
        + (comb(n3 + 2, 2) - comb(max(0, n3 - h) + 2, 2))
        + w
    )


def build_choose_call_table():
    dp = [[1] * 10 for _ in range(20)]
    for nn in range(1, 20):
        for kk in range(1, 10):
            dp[nn][kk] = 1 + dp[nn - 1][kk - 1] + dp[nn - 1][kk]
    return {(nn, kk): dp[nn][kk] for nn in range(20) for kk in range(10)}


CHOOSE_CALL_TABLE = build_choose_call_table()


def mix_rank_choose_args(cap_n, s):
    k, x, y, h, _w = s
    n1 = max(0, cap_n - k)
    n2 = max(0, n1 - x)
    n3 = max(0, n2 - y)
    n4 = max(0, n3 - h)
    return (
        (cap_n + 5, 5),
        (n1 + 5, 5),
        (n1 + 4, 4),
        (n2 + 4, 4),
        (n2 + 3, 3),
        (n3 + 3, 3),
        (n3 + 2, 2),
        (n4 + 2, 2),
    )


def gen_states(cap_n):
    out = []
    for k in range(min(cap_n, 8) + 1):
        for x in range(cap_n - k + 1):
            for y in range(cap_n - k - x + 1):
                for h in range(cap_n - k - x - y + 1):
                    for w in range(cap_n - k - x - y - h + 1):
                        out.append((k, x, y, h, w))
    return out


def supported_b(q, j, s):
    k, x, y, h, w = s
    cap = min(q, 9)
    if not (j <= 11 and k <= min(q, 8) and k + x + y + h + w <= cap):
        return False
    if j == 0:
        return 1 <= k and x == 0 and y == 0 and h == 0 and w == 0
    if j == 1:
        return h == 0 and w == 0
    if j == 2:
        return w == 0
    if j in (3, 11):
        return True
    return w == 0 or w == cap - k - x - y - h


def active_contract_core_b(q, cap_n, j, k, x, y, m, role, older):
    if not (
        k <= min(q, 8)
        and m <= 4
        and k + m <= 8
        and k + x + y + m + older <= cap_n
        and role < 3
        and (m != 0 or role == 0)
    ):
        return False
    if j == 0:
        return 1 <= k and x == 0 and y == 0 and m == 0 and role == 0 and older == 0
    if j == 1:
        return older == 0 and role == 0
    if j == 2:
        return role != 1
    if 3 <= j <= 9:
        return older == 0 or older == cap_n - k - x - y - m
    return True


def unpack_compact_edge(pack):
    mask60 = (1 << 60) - 1
    a = pack & 15
    b = (pack >> 4) & 15
    mask = (pack >> 8) & 0x1FFFFF
    rest0 = pack >> 29
    flat_w = (rest0 & mask60) if (mask & 1) else 0
    rest = (rest0 >> 60) if (mask & 1) else rest0
    m_sh = mask >> 1
    tot = flat_w
    shifts = []
    for s_idx in range(20):
        if m_sh & 1:
            w = rest & mask60
            rest >>= 60
            tot += w
            shifts.append((s_idx, w))
        m_sh >>= 1
    return a, b, tot, flat_w, tuple(shifts)


def parse_ebank_from_src(src):
    text = (src / "Uniform2752FinalPProductEBankDefs.lean").read_text()
    body = text.split("def sharedRawRankGroup ", 1)[1].split("  | _, _, _, _ => []", 1)[0]
    edge_groups = {}
    num_edges = 0
    max_edge_tot_w = 0
    for m in re.finditer(
        r"  \| (\d+), (\d+), (\d+), (\d+) => \[([^\]]*)\]", body, re.S
    ):
        sh, role, k, mm = int(m[1]), int(m[2]), int(m[3]), int(m[4])
        packs = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", m[5])]
        c_list = []
        for p in packs:
            a, b, tot_w, flat_w, nz_pairs = unpack_compact_edge(p)
            num_edges += 1
            max_edge_tot_w = max(max_edge_tot_w, tot_w)
            sh_w_sum = sum(w for _s, w in nz_pairs)
            assert tot_w == flat_w + sh_w_sum
            assert tot_w < (1 << 68)
            assert all(s_idx < 20 for s_idx, _w in nz_pairs)
            w_poly = sum(w << (144 * (19 - s_idx)) for s_idx, w in nz_pairs)
            c_list.append((a, b, flat_w, sh_w_sum, nz_pairs, w_poly))
        edge_groups[sh, role, k, mm] = tuple(c_list)
    assert len(edge_groups) == 234 and num_edges == 5138
    return edge_groups, max_edge_tot_w


def parse_guard_spec_from_src(src):
    """Parse guardMean, guardHist, guardBase1Num/Den from CellCommon.lean and verify GBankQ9..27Defs."""
    text = (src / "Uniform2752FinalPProductCellCommon.lean").read_text()
    mean_body = text.split("def guardMean ", 1)[1].split("  | _, _ => (1, 1)", 1)[0]
    guard_mean = {}
    for k_s, t_s, n_s, d_s in re.findall(
        r"\| (\d+), (\d+) => \((\d+), (\d+)\)", mean_body
    ):
        guard_mean[int(k_s), int(t_s)] = (int(n_s), int(d_s))
    assert len(guard_mean) == 16

    hist_body = text.split("def guardHist ", 1)[1].split("  | _, _ => none", 1)[0]
    guard_hist = {}
    for k_s, t_s, tot_s, pairs_s in re.findall(
        r"\| (\d+), (\d+) => some \((\d+), \[([^\]]+)\]\)", hist_body, re.S
    ):
        pts = tuple((int(x), int(c)) for x, c in re.findall(r"\((\d+),(\d+)\)", pairs_s))
        guard_hist[int(k_s), int(t_s)] = (int(tot_s), pts)
    assert set(guard_hist) == {(1, 0), (2, 0), (1, 1)}

    base_num = int(re.search(r"def guardBase1Num : ℕ := (\d+)", text)[1])
    base_den = int(re.search(r"def guardBase1Den : ℕ := (\d+)", text)[1])

    for q in CHOSEN_LOADS_19:
        gtxt = (src / f"Uniform2752FinalPProductGBankQ{q}Defs.lean").read_text()
        for idx in range(32):
            expected_sub = f"def gSub_{idx} : NatBank := eval% NatBank.build (guardFeeLeaf {q}) 7 {idx} 32"
            assert expected_sub in gtxt, (q, idx)
        assert f"def gBankQ{q} : NatBank :=" in gtxt

    return guard_mean, guard_hist, base_num, base_den


def build_lean_gbank(q, guard_mean, guard_hist, base_num, base_den):
    """Evaluate Lean's exact computeGuardFee(q, k, t, r) for all k <= min(q,8), t < 5, r < 49."""
    table = {}
    for k in range(min(q, 8) + 1):
        lanes = []
        for r in range(49):
            row = []
            for t in range(5):
                m_num, m_den = guard_mean.get((k, t), (1, 1))
                if r == 0 or k == 0:
                    val = ceil_div(m_num << 244, m_den)
                else:
                    th_n = k * base_num * (1 << r)
                    th_d = q * base_den
                    if (k, t) in guard_hist:
                        tot, pts = guard_hist[k, t]
                        two_p = 2 * th_n * 1020
                        p1020 = th_n * 1020
                        th_d2 = th_d * th_d
                        four_p = 4 * p1020
                        acc = 0
                        for x_val, cnt in pts:
                            x_thd = x_val * th_d
                            fs = x_thd * x_thd if x_thd <= two_p else (x_thd - p1020) * four_p
                            acc += cnt * fs
                        val = ceil_div(acc << 244, tot * 4 * th_n * th_d * 1040400)
                    else:
                        f1 = th_d * th_d if th_d <= 2 * th_n else (th_d - th_n) * 4 * th_n
                        val = ceil_div((m_num * f1) << 244, m_den * 4 * th_n * th_d)
                row.append(val)
            lanes.append(tuple(row))
        for r in range(48):
            for t in range(5):
                assert lanes[r + 1][t] <= lanes[r][t], (q, k, t, r)
        table[k] = tuple(lanes)
    return table


def arrivals_lean(h, w, free):
    r0, r1, r2, r3, r4 = 1, 0, 0, 0, 0
    for p in (1920,) * h + (480,) * w + (240,) * free:
        q0 = 79872 - p
        r0, r1, r2, r3, r4 = (
            q0 * r0,
            p * r0 + q0 * r1,
            p * r1 + q0 * r2,
            p * r2 + q0 * r3,
            p * r3 + 79872 * r4,
        )
    return (r0, r1, r2, r3, r4)


def parse_cell_defs_from_src(src, q, u):
    tag = f"{q}_{u}"
    text = (src / f"Uniform2752FinalPProductCell{tag}Defs.lean").read_text()
    shift_mask3 = int(re.search(r"abbrev shiftMask3Val : ℕ := (\d+)", text)[1])

    marker = f"def rawRad{tag} "
    end_marker = f"def radLeaf{tag} "
    span = text.split(marker, 1)[1].split(end_marker, 1)[0]
    raw_rad_bytes = len((marker + span).encode())
    rad = defaultdict(int)
    b = k = 0
    for line in span.splitlines():
        if mat := re.fullmatch(r"  \| (\d+) =>", line):
            b = int(mat[1])
        elif mat := re.fullmatch(r"      \| (\d+) =>", line):
            k = int(mat[1])
        elif mat := re.fullmatch(r"          \| (\d+) => (0x[0-9a-f]+)", line):
            rad[b, k, int(mat[1])] = int(mat[2], 16)

    q_part = text.split(f"def quota{tag} ", 1)[1].split("  | _ =>", 1)[0]
    quota = {}
    for idx_s, list_s in re.findall(r"\| (\d+) => \[([^\]]*)\]", q_part):
        quota[int(idx_s)] = tuple(
            (int(a), int(b_v), int(c))
            for a, b_v, c in re.findall(r"\((\d+),(\d+),(\d+)\)", list_s)
        )

    sc_part = text.split(f"def scalar0_{tag} ", 1)[1].split("  | _ => 0", 1)[0]
    scalar0 = [0] * (q + 1)
    for k_str, v_str in re.findall(r"\| (\d+) => (0x[0-9a-f]+)", sc_part):
        scalar0[int(k_str)] = int(v_str, 16)

    return raw_rad_bytes, rad, quota, tuple(scalar0), shift_mask3


def parse_tgt33_from_src(src):
    text = (src / "Uniform2752ColumnsTargets.lean").read_text()
    body = text.split("def tgt33 ", 1)[1].split("  | _, _ =>", 1)[0]
    targets = {}
    for m in re.finditer(
        r"  \| (\d+), (\d+) => \((\d+/\d+), (\d+/\d+), (\d+/\d+)\)", body
    ):
        kv, iv = int(m[1]), int(m[2])
        u = 16 if kv == 0 else 32
        q = iv + 1
        targets[q, u] = (Fraction(m[3]), Fraction(m[4]), Fraction(m[5]))
    assert len(targets) == 33
    return targets


def poly_pow_lean(r, a, b, init):
    p = list(init)
    for _ in range(r):
        left = [a * v for v in p + [0]]
        right = [b * v for v in [0] + p]
        p = [lv + rv for lv, rv in zip(left, right)]
    return p


def raw_offers_lean(q, u, rad, quota, j, s):
    """Exact line-for-line translation of CellCommon.rawOffers."""
    k, x, y, h, w = s
    n = q - k - x - y - h
    a_num, a_den = alpha_of(u, j)
    sel = poly_pow_lean(n - w, a_den, a_num, poly_pow_lean(w, 1, 2, [1]))
    sel_den = a_den ** (n - w)
    prec = 40 + 12 * (10 - j) + 80
    drop_acc = 0
    acc = []
    cap_q = min(q, 9)
    for t, z in enumerate(sel):
        if z == 0:
            continue
        for l in range(h + 1):
            m = t + l
            rem = h - l
            if k + m > 8 or m > 4 or q - n + t > 9:
                drop_acc += (
                    z
                    * comb(h, l)
                    * (4 ** l)
                    * (111 ** rem)
                    * (100 ** (h - rem))
                    * rad[j, k, m]
                )
            else:
                if t == 1 and l == 0:
                    raw = (
                        (0, (n - w) * a_num * 40, a_den * 39),
                        (1, w * a_num * 40, a_den * 39),
                    )
                else:
                    mult = (4 ** l) if l >= 2 else 1
                    raw = (
                        (
                            2 if l == 1 else 0,
                            z * comb(h, l) * (40 ** m) * mult,
                            sel_den * (39 ** m),
                        ),
                    )
                max_w = cap_q - k - x - y - m
                if 3 <= j <= 9 and 0 < rem < max_w:
                    chord = ((0, max_w - rem, max_w), (max_w, rem, max_w))
                else:
                    chord = ((rem, 1, 1),)
                mix = quota.get(min(q, q - n + w + t), ((0, 1, 1),)) if j == 3 else ((0, 1, 1),)
                for r_role, r_num, r_den in raw:
                    if r_num == 0:
                        continue
                    for c_old, c_num, c_den in chord:
                        if c_num == 0:
                            continue
                        for m_sh, m_num, m_den in mix:
                            if m_num == 0:
                                continue
                            wt = ceil_div((r_num * c_num * m_num) << 20, r_den * c_den * m_den)
                            acc.append((m, r_role, c_old, m_sh, wt))
    pay_num = drop_acc * (40 ** n) * (111 ** (2 * (x + y)))
    pay_den = sel_den * (100 ** h) * (39 ** n) * (100 ** (2 * (x + y))) * (1 << (244 - prec))
    return ceil_div(pay_num, pay_den), tuple(acc)


def guard_layer_verified(q, supp11, gbank_q):
    """Evaluate j=11 guard on EVERY supported state and verify exact (k, x+y, h, w) invariance."""
    kd_seen = {}
    v11 = {}
    pad11 = {}
    comparisons = 0
    for s in supp11:
        k, x, y, h, w = s
        n = q - k - x - y - h
        dist = arrivals_lean(h, w, n - w)
        den = (1 << 204) * (79872 ** (n + h))
        lanes = tuple(
            ceil_div(sum(a * b for a, b in zip(dist, lane)), den)
            for lane in gbank_q[k]
        )
        assert lanes[0] < (1 << 76), (q, s, lanes[0].bit_length())
        panel = sum(lanes[r] << (144 * (r - 1)) for r in range(1, 49))
        pad = pad_panel_72(lanes[0], panel)
        assert (lanes[0], pad) != (1, 0)
        kd = (k, x + y, h, w)
        comparisons += 1
        if kd in kd_seen:
            assert kd_seen[kd] == (lanes, pad), (q, s, kd)
        else:
            kd_seen[kd] = (lanes, pad)
        v11[s] = lanes
        pad11[s] = pad
    return v11, pad11, len(kd_seen), comparisons


def step_layer_verified(q, u, cap_n, j, supp_j, rad, quota, edge_groups, next_v, next_pad):
    """Evaluate block j, comparing rawOffers on EVERY supported state against (k, x+y, h, w)."""
    sh = shape_of(u, j)
    mask67 = (1 << (144 * 67)) - 1
    mask70 = (1 << (144 * 70)) - 1
    mask51 = (1 << (144 * 51)) - 1
    ones51 = sum(1 << (144 * i) for i in range(51))

    kd_offers = {}
    demanded_cores = set()
    state_kd = {}
    offer_comparisons = 0
    for s in supp_j:
        k, x, y, h, w = s
        pay, terms = raw_offers_lean(q, u, rad, quota, j, s)
        kd = (k, x + y, h, w)
        state_kd[s] = kd
        offer_comparisons += 1
        if kd in kd_offers:
            assert kd_offers[kd][0] == pay and kd_offers[kd][1] == terms, (q, u, j, s)
        else:
            dedup = Counter()
            for m, role, older, shift, wt in terms:
                dedup[m, role, older, shift] += wt
            kd_offers[kd] = (pay, terms, tuple(dedup.items()))
        for (m, role, older, _shift), _wt in kd_offers[kd][2]:
            demanded_cores.add((k, x, y, m, role, older))

    core_vals = {}
    poly_muls = 0
    small_shifts = 0
    edge_evals = 0
    max_j3_ctop = 0
    fastrank_checks = 0

    for core in demanded_cores:
        ck, cx, cy, cm, role, colder = core
        grp = edge_groups.get((sh, role, ck, cm), ())
        edge_evals += len(grp)
        ctop = 0
        if j == 3:
            h51 = 0
            for a, b, flat_w, sh_w_sum, nz_pairs, w_poly in grp:
                ns = (ck + cm - a - b, cy + b, a, cx, colder)
                assert fast_rank(cap_n, ns) == mix_rank(cap_n, ns)
                fastrank_checks += 1
                ntop = next_v[ns][0]
                npad = next_pad[ns]
                assert ntop < (1 << 76)
                ctop += (flat_w + sh_w_sum) * ntop
                if len(nz_pairs) >= 4:
                    poly_muls += 1
                    sh51 = ((w_poly * (npad & mask70)) >> (144 * 19)) & mask51
                else:
                    small_shifts += len(nz_pairs)
                    sh51 = sum(w * ((npad >> (144 * s_idx)) & mask51) for s_idx, w in nz_pairs)
                h51 += flat_w * ntop * ones51 + sh51
            max_j3_ctop = max(max_j3_ctop, ctop)
            assert ctop < R144, (q, u, core)
            core_vals[core] = (ctop, h51)
        else:
            cpanel = 0
            for a, b, flat_w, sh_w_sum, nz_pairs, w_poly in grp:
                ns = (ck + cm - a - b, cy + b, a, cx, colder)
                assert fast_rank(cap_n, ns) == mix_rank(cap_n, ns)
                fastrank_checks += 1
                ntop = next_v[ns][0]
                npad = next_pad[ns]
                assert ntop < (1 << 76)
                ctop += (flat_w + sh_w_sum) * ntop
                if len(nz_pairs) >= 4:
                    poly_muls += 1
                    sh48 = ((w_poly * (npad & mask67)) >> (144 * 19)) & PANEL_MASK
                else:
                    small_shifts += len(nz_pairs)
                    sh48 = sum(w * ((npad >> (144 * s_idx)) & PANEL_MASK) for s_idx, w in nz_pairs)
                cpanel += flat_w * ntop * PANEL_ONES + sh48
            core_vals[core] = (ctop, cpanel)

    cur_v = {}
    cur_pad = {}
    max_step_top = 0
    dedup_terms_used = 0
    raw_terms_used = 0
    state_raw_terms = {}

    for s in supp_j:
        k, x, y, _h, _w = s
        pay, raw_terms, dedup_items = kd_offers[state_kd[s]]
        state_raw_terms[s] = raw_terms
        raw_terms_used += len(raw_terms)
        dedup_terms_used += len(dedup_items)

        acc_top = pay
        acc_panel = pay * PANEL_ONES
        if j == 3:
            for (m, role, older, shift), wt in dedup_items:
                ctop, h51 = core_vals[k, x, y, m, role, older]
                acc_top += wt * ctop
                acc_panel += wt * ((h51 >> (144 * shift)) & PANEL_MASK)
        else:
            for (m, role, older, _shift), wt in dedup_items:
                ctop, cpanel = core_vals[k, x, y, m, role, older]
                acc_top += wt * ctop
                acc_panel += wt * cpanel

        max_step_top = max(max_step_top, acc_top)
        assert acc_top + (1 << 68) - 1 < R144, (q, u, j, s)
        out_top = (acc_top + (1 << 68) - 1) >> 68
        assert out_top < (1 << 76)
        out_panel = ((acc_panel + ROUND_68) >> 68) & OUT_PANEL_MASK
        pad = pad_panel_72(out_top, out_panel)
        assert (out_top, pad) != (1, 0), (q, u, j, s)
        lanes = (out_top,) + tuple(
            (out_panel >> (144 * (r - 1))) & SLOT_MASK for r in range(1, 49)
        )
        cur_v[s] = lanes
        cur_pad[s] = pad

    return {
        "v": cur_v,
        "pad": cur_pad,
        "kd_offers": len(kd_offers),
        "offer_comparisons": offer_comparisons,
        "demanded_cores": len(demanded_cores),
        "edge_evals": edge_evals,
        "poly_muls": poly_muls,
        "small_shifts": small_shifts,
        "max_j3_ctop": max_j3_ctop,
        "max_step_top": max_step_top,
        "raw_terms": raw_terms_used,
        "dedup_terms": dedup_terms_used,
        "fastrank_checks": fastrank_checks,
        "state_raw_terms": state_raw_terms,
        "core_vals_4": core_vals if j == 4 else None,
    }


def parse_chain_guard_seeds_from_src(src):
    """Compute Lean's exact ChainGuard.raw(k, n) directly from src/Alias29GuardNumbers.lean."""
    text = (src / "Alias29GuardNumbers.lean").read_text()
    denom = 1020 ** 4 * 6120 ** 3
    assert "def denom : ℕ := 1020^4*6120^3" in text
    cnum = {}
    body = text.split("def cellNum ", 1)[1].split("  | _,_ => denom", 1)[0]
    for line in body.splitlines():
        if m := re.search(r"\| (\d+),(\d+) => if sq then (\d+) else (\d+)", line):
            cnum[int(m[1]), int(m[2])] = int(m[4])
        elif m := re.search(r"\| (\d+),(\d+) => (\d+)", line):
            cnum[int(m[1]), int(m[2])] = int(m[3])
    assert len(cnum) == 16

    def raw_seed(k, n):
        if k >= 4:
            return 1 << 244
        f = [cnum.get((k, r), denom) for r in range(5)]
        best = 0
        for j in range(n + 1):
            t0, t1, t2, t3, t4 = f
            for a in (48,) * j + (6,) * (n - j):
                b0 = 2048 - a
                t0, t1, t2, t3, t4 = (
                    b0 * t0 + a * t1,
                    b0 * t1 + a * t2,
                    b0 * t2 + a * t3,
                    b0 * t3 + a * t4,
                    2048 * t4,
                )
            val = ceil_div(t0 * (1 << 244) * (100 ** j), denom * (2048 ** n) * (111 ** j))
            if val > best:
                best = val
        return best

    return {(k, n): raw_seed(k, n) for k in range(29) for n in range(29 - k)}


def compute_full_low_from_alphabet_src(src):
    """Extract all 2,204 fullLow(s, k, m, i) survivor rows from src/Alias29Alphabet.lean
    and verify KeyTree leaf coverage in src/Uniform2752FinalPProductFullLowDefs.lean."""
    alpha_src = (src / "Alias29Alphabet.lean").read_text()
    fl_src = (src / "Uniform2752FinalPProductFullLowDefs.lean").read_text()
    bin_u = 1 << 224
    signs = [(eps, (-1) ** sum(eps)) for eps in product(range(2), repeat=4)]

    full_low = {}
    for sh, (name, size, start) in enumerate(SHAPES_META):
        kt_span = fl_src.split(f"def kt{sh} : KeyTree :=", 1)[1].split("set_option", 1)[0]
        kt_quads = {
            (int(a, 16), int(b, 16), int(c, 16), int(d, 16))
            for a, b, c, d in re.findall(
                r"\.leaf (0x[0-9a-f]+) (0x[0-9a-f]+) (0x[0-9a-f]+) (0x[0-9a-f]+)",
                kt_span,
            )
        }

        (bank_hex,) = re.findall(rf"def {name} : Nat := 0x([0-9a-fA-F]+)", alpha_src)
        val = int(bank_hex, 16)
        words = [tuple((val >> (16 * i + 4 * d)) & 15 for d in range(4)) for i in range(size)]
        end = tuple(max(col) + 1 for col in zip(*words))
        below = [
            [sum(1 << i for i, w in enumerate(words) if w[d] < x) for x in range(lim + 1)]
            for d, lim in enumerate(end)
        ]
        hats = [
            sum(
                max(0, min(4096 * n - (2048 * size >> b), (4096 * size >> b) - 2048 * n))
                * (bin_u ** b)
                for b in range(12)
            )
            for n in range(size + 1)
        ]
        signed = Counter()
        for y in product(*(range(n) for n in end)):
            a, b, c, d = y
            mass = (
                below[0][a + 1] & below[1][b + 1] & below[2][c + 1] & below[3][d + 1]
            ).bit_count()
            if mass:
                for eps, sgn in signs:
                    signed[tuple(v + e for v, e in zip(y, eps))] += sgn * hats[mass]

        factors = Counter()
        for x, coeff in signed.items():
            if not coeff:
                continue
            full = tuple(v == lim for v, lim in zip(x, end))
            counts = {}
            for lo in range(5):
                bits = (1 << size) - 1
                counts[lo, lo] = size
                for d in range(lo, 4):
                    bits &= below[d][x[d]]
                    counts[lo, d + 1] = bits.bit_count()
            z = [0] * 9
            for (lo, hi), cnt in counts.items():
                if 0 < lo <= start or (hi < 4 and not full[hi]):
                    continue
                col = (3 if lo else 0) + (2 if hi == 4 else int(hi == 0))
                scale = 1 << (lo if hi == 4 else 3 + lo - hi)
                term = (scale >> bool(lo)) * cnt
                z[col] += term
                if lo:
                    z[col + 3] += term
            for i in range(start, 4):
                send = 8 * counts[i, i + 1]
                z[3 + (i == 0)] += 8 * counts[i, i] * full[i]
                z[3 + (i < 2)] += send
            wt = (coeff + bin_u // 2) % (bin_u - 1) - bin_u // 2
            assert wt % 2048 == 0
            quad = (z[0] + z[1], z[2], z[3] + z[4], z[5])
            factors[quad] += wt // 2048

        for quad, wt in factors.items():
            if wt:
                assert quad in kt_quads, (sh, quad)

        res = {(k, m): [0] * (k + m + 1) for k in range(29) for m in range(29 - k if sh else 1)}
        for (qa, qb, qc, qd), wt in factors.items():
            if not wt:
                continue
            center = [wt]
            for k in range(29):
                poly = center
                for m in range(29 - k if sh else 1):
                    row = res[k, m]
                    for idx, pv in enumerate(poly):
                        row[idx] += pv
                    poly = [qc * x0 + qd * y0 for x0, y0 in zip(poly + [0], [0] + poly)]
                center = [qa * x0 + qb * y0 for x0, y0 in zip(center + [0], [0] + center)]
        for (k, m), row in res.items():
            assert all(0 <= v < (1 << 768) for v in row)
            full_low[sh, k, m] = tuple(row)
    assert len(full_low) == 2204
    return full_low


def parse_scalar_valt_from_src(src):
    """Parse all 33 chosen valT_{q}_{u} tables directly from ScalarCellsA..E.lean."""
    chosen_tags = {f"{q}_{u}": q for q, u in CHOSEN_33}
    valt = {}
    for p in sorted(src.glob("Uniform2752FinalPProductScalarCells*.lean")):
        txt = p.read_text()
        for m in re.finditer(r"def valT_(\d+_\d+) \(b k' : ℕ\) : ℕ :=", txt):
            tag = m[1]
            if tag not in chosen_tags:
                continue
            q = chosen_tags[tag]
            span = txt[m.end() :].split("set_option", 1)[0].split("theorem", 1)[0]
            hexes = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", span)]
            assert len(hexes) == 12 * (q + 1), (tag, len(hexes))
            rows = {}
            pos = 0
            for b in range(11, -1, -1):
                vals_desc = hexes[pos : pos + q + 1]
                pos += q + 1
                rows[b] = tuple(reversed(vals_desc))
            valt[tag] = rows
    assert len(valt) == 33
    return valt


def sel_pair_int(p, d_rate, cap_n, w, i, j):
    return (
        (d_rate ** w)
        * (100 ** w)
        * (111 ** (cap_n - w))
        * comb(w, i)
        * (4 ** i)
        * comb(cap_n - w, j)
        * (p ** j)
        * (d_rate ** (cap_n - w - j))
    )


def sel_diag(p, d_rate, cap_n, w, m):
    tot = 0
    for i in range(w + 1):
        if i <= m and m - i <= cap_n - w:
            tot += sel_pair_int(p, d_rate, cap_n, w, i, m - i)
    return tot


def sel_weight_int(p, d_rate, cap_n, w, m):
    tot = 0
    for i in range(w + 1):
        for j in range(cap_n - w + 1):
            if i + j == m:
                tot += sel_pair_int(p, d_rate, cap_n, w, i, j)
    return tot


def verify_c1e_scalar_and_radii(src, cell_defs):
    """Exercise selDiag, shared 8-rate cMatBank, and stack/radii synthesis against all 33 cells."""
    seeds = parse_chain_guard_seeds_from_src(src)
    full_low = compute_full_low_from_alphabet_src(src)
    valt_src = parse_scalar_valt_from_src(src)

    distinct_rate_n = set()
    base_scalar_pairs = 0
    seldiag_scalar_pairs = 0
    for q, u in CHOSEN_33:
        for b in range(11):
            p, d_rate = scalar_rate_of(u, b)
            for kp in range(q + 1):
                n_rem = q - kp
                distinct_rate_n.add((p, d_rate, n_rem))
                base_scalar_pairs += (n_rem + 1) * sum(
                    (w + 1) * (n_rem - w + 1) for w in range(n_rem + 1)
                )
                seldiag_scalar_pairs += ((n_rem + 1) ** 2 * (n_rem + 2)) // 2

    cmat_bank = {}
    seldiag_checked = 0
    for p, d_rate, n_rem in sorted(distinct_rate_n):
        mat = []
        for w in range(n_rem + 1):
            row = []
            for m in range(n_rem + 1):
                sd = sel_diag(p, d_rate, n_rem, w, m)
                assert sd == sel_weight_int(p, d_rate, n_rem, w, m), (p, d_rate, n_rem, w, m)
                seldiag_checked += 1
                row.append(sd)
            mat.append(tuple(row))
        cmat_bank[p, d_rate, n_rem] = tuple(mat)

    shared_cmat_pairs = sum(
        ((n_rem + 1) ** 2 * (n_rem + 2)) // 2 for (_p, _d, n_rem) in distinct_rate_n
    )

    pow12321 = [12321 ** i for i in range(29)]
    pow10000 = [10000 ** i for i in range(29)]
    pow111 = [111 ** i for i in range(29)]
    pow100 = [100 ** i for i in range(29)]

    valt_entries_checked = 0
    rad_entries_checked = 0
    scalar0_entries_checked = 0

    for q, u in CHOSEN_33:
        tag = f"{q}_{u}"
        rad_lit, _quota, scalar0_lit, _sm3 = cell_defs[q, u]
        vt_lit = valt_src[tag]

        stack_v = {11: tuple(seeds[kp, q - kp] for kp in range(q + 1))}
        assert stack_v[11] == vt_lit[11], tag
        valt_entries_checked += q + 1

        for b in range(10, -1, -1):
            sh = scalar_shape_of(u, b)
            r_alph = ALPHABETS[sh]
            r32 = 32768 * r_alph
            r16 = 16 * r_alph
            p, d_rate = scalar_rate_of(u, b)
            next_t = stack_v[b + 1]
            cur_row = []
            for kp in range(q + 1):
                n_rem = q - kp
                cmat = cmat_bank[p, d_rate, n_rem]
                y_mat = []
                for m in range(n_rem + 1):
                    fl_row = full_low.get((sh, kp, m), ())
                    r32_pow = r32 ** (n_rem - m)
                    deg = kp + m
                    row_y = [0] * (q + 1)
                    for idx in range(min(q, deg) + 1):
                        fl_v = fl_row[idx] if idx < len(fl_row) else 0
                        if fl_v:
                            pw = deg - idx
                            row_y[idx] = fl_v * r32_pow * pow12321[pw] * pow10000[q - pw]
                    y_mat.append(row_y)
                num_acc = 0
                for idx in range(q + 1):
                    nt_i = next_t[idx]
                    if nt_i == 0:
                        continue
                    p_max = max(
                        sum(cmat[w][m] * y_mat[m][idx] for m in range(n_rem + 1))
                        for w in range(n_rem + 1)
                    )
                    num_acc += p_max * nt_i
                y_common_den = r_alph * (r16 ** kp) * (r32 ** n_rem) * pow10000[q]
                div = (d_rate ** n_rem) * pow111[n_rem] * y_common_den
                cur_row.append(ceil_div(num_acc, div))
            stack_v[b] = tuple(cur_row)
            assert stack_v[b] == vt_lit[b], (tag, b)
            valt_entries_checked += q + 1

            for kp in range(min(8, q) + 1):
                for m in range(q - kp + 1):
                    fl_row = full_low.get((sh, kp, m), ())
                    deg = kp + m
                    acc_r = 0
                    for i in range(deg + 1):
                        fl_v = fl_row[i] if i < len(fl_row) else 0
                        if fl_v:
                            acc_r += fl_v * next_t[i] * pow12321[deg - i] * pow10000[i]
                    f_denom = r_alph * (r16 ** kp) * (r32 ** m) * pow10000[deg]
                    rad_gen = ceil_div(acc_r, f_denom)
                    assert rad_gen == rad_lit.get((b, kp, m), 0), (tag, b, kp, m)
                    rad_entries_checked += 1

        for kp in range(9, q + 1):
            assert stack_v[0][kp] == scalar0_lit[kp], (tag, kp)
            scalar0_entries_checked += 1

    return {
        "base_scalar_pairs": base_scalar_pairs,
        "seldiag_scalar_pairs": seldiag_scalar_pairs,
        "shared_cmat_pairs": shared_cmat_pairs,
        "distinct_rate_n": len(distinct_rate_n),
        "seldiag_checked": seldiag_checked,
        "valt_checked": valt_entries_checked,
        "rad_checked": rad_entries_checked,
        "scalar0_checked": scalar0_entries_checked,
    }


def verify_tgt33_readouts(q, u, scalar0, v0_map, exp_tgt):
    rho = Fraction(40, 39)
    a_wt = Fraction(1) if u == 16 else Fraction(15, 82)
    b_wt = Fraction(0) if u == 16 else Fraction(67, 82)
    mean_sum = h2_sum = fee_sum = Fraction(0)
    for kp in range(1, q + 1):
        w_root = Fraction(u * comb(q, kp) * ((u - 1) ** (q - kp)), u ** q)
        if kp > 8:
            l_const = Fraction(scalar0[kp], u * (1 << 244))
            mean_sum += w_root * l_const
            h2_sum += w_root * l_const
            fee_sum += w_root * l_const
        else:
            sc = Fraction(1, u * (rho ** (q - kp)) * (1 << 172))
            v0 = v0_map[kp, 0, 0, 0, 0]
            mean_sum += w_root * sc * v0[0]
            h2_sum += w_root * sc * (a_wt * v0[14] + b_wt * v0[15])
            fee_sum += w_root * sc * (a_wt * v0[16] + b_wt * v0[17])
    assert (mean_sum, h2_sum, fee_sum) == exp_tgt, (q, u)


def main():
    src = ROOT / "src"
    edge_groups, max_edge_tot_w = parse_ebank_from_src(src)
    guard_mean, guard_hist, base_num, base_den = parse_guard_spec_from_src(src)
    lean_gbanks = {
        q: build_lean_gbank(q, guard_mean, guard_hist, base_num, base_den)
        for q in CHOSEN_LOADS_19
    }
    tgt33 = parse_tgt33_from_src(src)

    fastrank_state_checks = 0
    for cap_n in (6, 7, 8, 9):
        for idx, st in enumerate(gen_states(cap_n)):
            assert fast_rank(cap_n, st) == mix_rank(cap_n, st)
            fastrank_state_checks += 1

    unchosen_files = []
    for q, u in UNCHOSEN_7:
        unchosen_files.extend(sorted(src.glob(f"Uniform2752FinalPProductCell{q}_{u}*.lean")))
    for q in (7, 8):
        unchosen_files.extend(sorted(src.glob(f"Uniform2752FinalPProductGBankQ{q}*.lean")))
    unchosen_files.extend(sorted(src.glob("Uniform2752FinalPProductRootCostV4*.lean")))
    unchosen_bytes = sum(p.stat().st_size for p in unchosen_files)

    out_of_closure_broken = [
        src / "Uniform2752FinalPProductRootCostV5.lean",
        src / "Uniform2752SecurityInputs.lean",
        src / "Uniform2752QuietCellBankAll.lean",
        *[
            src / f"Uniform2752QuietCell{q}_{u}Bank.lean"
            for q, u in UNCHOSEN_7
            if (q, u) != (6, 16)
        ],
    ]
    assert all(p.is_file() for p in out_of_closure_broken)

    chosen_cell_files = []
    raw_rad_33_bytes = 0
    u32_step_c_to_f_files = []
    j3_extra_b_files = []
    step_g_33_files = []
    cell_defs = {}
    for q, u in CHOSEN_33:
        chosen_cell_files.extend(sorted(src.glob(f"Uniform2752FinalPProductCell{q}_{u}*.lean")))
        rb, rad_d, quota_d, sc0, sm3 = parse_cell_defs_from_src(src, q, u)
        raw_rad_33_bytes += rb
        cell_defs[q, u] = (rad_d, quota_d, sc0, sm3)
        step_g_33_files.append(src / f"Uniform2752FinalPProductCell{q}_{u}StepG.lean")
        if u == 32:
            for suf in ("StepC", "StepD1", "StepD", "StepE1", "StepE", "StepF1", "StepF"):
                u32_step_c_to_f_files.append(src / f"Uniform2752FinalPProductCell{q}_{u}{suf}.lean")
        for suf in ("StepB1b", "StepB2a", "StepB2"):
            j3_extra_b_files.append(src / f"Uniform2752FinalPProductCell{q}_{u}{suf}.lean")
    scalar_files = sorted(src.glob("Uniform2752FinalPProductScalarCells*.lean"))
    scalar_bytes = sum(p.stat().st_size for p in scalar_files)

    for q in SHARED_LOADS_14:
        rad16 = cell_defs[q, 16][0]
        rad32 = cell_defs[q, 32][0]
        for j in range(4, 11):
            for k in range(min(q, 8) + 1):
                for m in range(q - k + 1):
                    assert rad16.get((j, k, m), 0) == rad32.get((j, k, m), 0), (q, j, k, m)

    c1e_stats = verify_c1e_scalar_and_radii(src, cell_defs)

    max_step_top = 0
    max_bank_top = 0
    max_j3_ctop = 0
    guard_kd_profiles_19 = 0
    guard_kd_comparisons = 0
    offer_kd_comparisons = 0
    fastrank_edge_checks = 0

    base_contract_evals = 0
    base_edge_evals = 0
    base_shift_ops = 0
    base_offer_calls = 0
    base_term_lookups = 0
    base_step_lane_checks = 0
    base_wf_field_reads = 0
    base_guard_arrival_calls = 0
    base_choose_uncached_whnf = 0
    base_choose_decl_cached_whnf = 0

    post_contract_evals = 0
    post_edge_evals = 0
    post_poly_edge_muls = 0
    post_small_shift_ops = 0
    post_offer_kd_calls = 0
    post_dedup_term_lookups = 0
    active_core_total = 0
    demanded_core_total = 0
    c1a_recomputed_layer_matches = 0

    u16_layers_cache = {}
    for q, u in sorted(CHOSEN_33, key=lambda c: (c[0], c[1])):
        cap_n = min(q, 9)
        all_states = gen_states(cap_n)
        supp_by_j = {j: [s for s in all_states if supported_b(q, j, s)] for j in range(12)}
        rad, quota, scalar0, shift_mask3 = cell_defs[q, u]

        for j in range(12):
            base_wf_field_reads += len(supp_by_j[j]) * 120
        base_guard_arrival_calls += len(supp_by_j[11]) * 49

        v_layers = {}
        pad_layers = {}
        v11, pad11, kd11, g_cmp11 = guard_layer_verified(q, supp_by_j[11], lean_gbanks[q])
        guard_kd_comparisons += g_cmp11
        if u == 16:
            guard_kd_profiles_19 += kd11
        else:
            assert v11 == u16_layers_cache[q]["v"][11], q
            assert pad11 == u16_layers_cache[q]["pad"][11], q
            c1a_recomputed_layer_matches += 1
        v_layers[11], pad_layers[11] = v11, pad11
        max_bank_top = max(max_bank_top, max(v[0] for v in v11.values()))

        layer_stats = {}
        for j in range(10, -1, -1):
            sh = shape_of(u, j)
            shared_with_16 = u == 32 and q in SHARED_LOADS_14 and j >= 5
            shared_cbank4 = u == 32 and q in SHARED_LOADS_14 and j == 4

            shifts_j = [sh3 for sh3 in range(4) if (shift_mask3 >> sh3) & 1] if j == 3 else [0]
            active_cores_j = 0
            c_sub_slices = 256 if j == 3 else 64
            c_depth = (14 if cap_n <= 7 else 15) if j == 3 else (12 if cap_n <= 8 else 13)
            slice_mask = c_sub_slices - 1
            slice_seen_choose = [set() for _ in range(c_sub_slices)]

            for cs in all_states:
                ck, cx, cy, cm, colder = cs
                r5 = fast_rank(cap_n, cs)
                for role in range(3):
                    if active_contract_core_b(q, cap_n, j, ck, cx, cy, cm, role, colder):
                        active_cores_j += 1
                        grp = edge_groups.get((sh, role, ck, cm), ())
                        n_sh = len(shifts_j)
                        base_contract_evals += n_sh
                        base_edge_evals += n_sh * len(grp)
                        for sh3 in shifts_j:
                            c_idx = (r5 * 3 + role) * 4 + sh3 if j == 3 else (r5 * 3 + role)
                            assert c_idx < (1 << c_depth)
                            sl = c_idx & slice_mask
                            seen = slice_seen_choose[sl]
                            for a, b, _fw, _sw, nz_pairs, _wp in grp:
                                ns = (ck + cm - a - b, cy + b, a, cx, colder)
                                for ch_arg in mix_rank_choose_args(cap_n, ns):
                                    base_choose_uncached_whnf += CHOOSE_CALL_TABLE[ch_arg]
                                    if ch_arg not in seen:
                                        seen.add(ch_arg)
                                        base_choose_decl_cached_whnf += CHOOSE_CALL_TABLE[ch_arg]
                                base_shift_ops += len(nz_pairs)

            base_offer_calls += len(supp_by_j[j])
            base_step_lane_checks += len(supp_by_j[j]) * 49

            res = step_layer_verified(
                q, u, cap_n, j, supp_by_j[j], rad, quota, edge_groups,
                v_layers[j + 1], pad_layers[j + 1],
            )
            v_layers[j] = res["v"]
            pad_layers[j] = res["pad"]
            layer_stats[j] = res

            offer_kd_comparisons += res["offer_comparisons"]
            fastrank_edge_checks += res["fastrank_checks"]
            max_step_top = max(max_step_top, res["max_step_top"])
            max_j3_ctop = max(max_j3_ctop, res["max_j3_ctop"])
            max_bank_top = max(max_bank_top, max(v[0] for v in res["v"].values()))

            sf_seen = [set() for _ in range(32)]
            st_terms_map = res["state_raw_terms"]
            for idx_st, st in enumerate(all_states):
                r_terms = st_terms_map.get(st)
                if r_terms is None:
                    continue
                sl = idx_st // 64
                seen = sf_seen[sl]
                for m_t, _rl, old_t, _sh_t, _wt in r_terms:
                    for ch_arg in mix_rank_choose_args(cap_n, (st[0], st[1], st[2], m_t, old_t)):
                        base_choose_uncached_whnf += CHOOSE_CALL_TABLE[ch_arg]
                        if ch_arg not in seen:
                            seen.add(ch_arg)
                            base_choose_decl_cached_whnf += CHOOSE_CALL_TABLE[ch_arg]

            base_term_lookups += res["raw_terms"]

            if shared_with_16:
                assert res["v"] == u16_layers_cache[q]["v"][j], (q, j)
                assert res["pad"] == u16_layers_cache[q]["pad"][j], (q, j)
                c1a_recomputed_layer_matches += 1
                continue

            post_offer_kd_calls += res["kd_offers"]
            post_dedup_term_lookups += res["dedup_terms"]

            if not shared_cbank4:
                active_core_total += active_cores_j
                demanded_core_total += res["demanded_cores"]
                post_contract_evals += res["demanded_cores"]
                post_edge_evals += res["edge_evals"]
                post_poly_edge_muls += res["poly_muls"]
                post_small_shift_ops += res["small_shifts"]
            else:
                c4_16 = u16_layers_cache[q]["stats"][4]["core_vals_4"]
                assert res["core_vals_4"] == c4_16, q
                c1a_recomputed_layer_matches += 1

        if u == 16 and q in SHARED_LOADS_14:
            u16_layers_cache[q] = {"v": v_layers, "pad": pad_layers, "stats": layer_stats}

        verify_tgt33_readouts(q, u, scalar0, v_layers[0], tgt33[q, u])

    assert c1a_recomputed_layer_matches == 14 * 8

    lines = [
        f"part0_unchosen_retirement: in_closure_files={len(unchosen_files)} in_closure_bytes={unchosen_bytes} out_of_closure_broken={len(out_of_closure_broken)}",
        f"chosen_33_inventory: cell_files={len(chosen_cell_files)} raw_rad_bytes={raw_rad_33_bytes} scalar_files={len(scalar_files)} scalar_bytes={scalar_bytes}",
        f"c1a_width_share_14_loads: u32_step_c_to_f_excl_g_files={len(u32_step_c_to_f_files)} u32_step_c_to_f_excl_g_bytes={sum(p.stat().st_size for p in u32_step_c_to_f_files)} recomputed_equal_layers={c1a_recomputed_layer_matches}",
        f"c1b_j3_51lane_and_fastrank: extra_b_files={len(j3_extra_b_files)} extra_b_bytes={sum(p.stat().st_size for p in j3_extra_b_files)} max_j3_ctop_bits={max_j3_ctop.bit_length()} fastrank_checks={fastrank_state_checks + fastrank_edge_checks} choose_uncached_whnf={base_choose_uncached_whnf} choose_decl_cached_whnf={base_choose_decl_cached_whnf}",
        f"c1c_rounded_eq_and_guard: step_g_files={len(step_g_33_files)} step_g_bytes={sum(p.stat().st_size for p in step_g_33_files)} max_step_top_bits={max_step_top.bit_length()} max_bank_top_bits={max_bank_top.bit_length()} max_edge_tot_w_bits={max_edge_tot_w.bit_length()} wf_reads={base_wf_field_reads}->0 step_lane_checks={base_step_lane_checks}->0 guard_arrivals={base_guard_arrival_calls}->{guard_kd_profiles_19} guard_kd_comparisons={guard_kd_comparisons}",
        f"c1d_contracts_and_offers: contracts={base_contract_evals}->{post_contract_evals} edges={base_edge_evals}->{post_edge_evals} shift_ops={base_shift_ops}->(poly_muls={post_poly_edge_muls}+small_shifts={post_small_shift_ops}) offers={base_offer_calls}->{post_offer_kd_calls} offer_kd_comparisons={offer_kd_comparisons} terms={base_term_lookups}->{post_dedup_term_lookups} demanded_ratio={demanded_core_total}/{active_core_total}",
        f"c1e_scalar_synthesis: selpair_calls={c1e_stats['base_scalar_pairs']}->seldiag={c1e_stats['seldiag_scalar_pairs']}->shared_cmat={c1e_stats['shared_cmat_pairs']} distinct_rate_n={c1e_stats['distinct_rate_n']} seldiag_checked={c1e_stats['seldiag_checked']} valt_checked={c1e_stats['valt_checked']} rad_checked={c1e_stats['rad_checked']} scalar0_checked={c1e_stats['scalar0_checked']} literal_rad_plus_valT_bytes={raw_rad_33_bytes + scalar_bytes}",
    ]
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
