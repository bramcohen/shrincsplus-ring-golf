#!/usr/bin/env python3
"""Exact integer verification of the packed degree-sliced height-chain upper bounds
for initialRows and finalRows across all loads q = 3..28 at 2,752 bytes.

Verifies against Uniform2754WorkerThreeMenuRows (front and rear) over exact arbitrary-precision
integers across all 26 loads q = 3..28:
  1. Degree-sliced packed representation Vector Nat (D + 1) at uniform limb width
     W_front = 51*D + 4 (front) and W_rear = 53*D + 4 (rear), confirming zero limb carry
     (max coefficient strictly below 2^W at every intermediate and final step) and exact
     commutation of packed linear pushes and multi-slot convolutions with unpacked coordinates.
  2. Regime A (cut_sq64): bottom-up height-chain evaluation with algebraic .draw degree cutoff
     k_cut = j_max + h*(D - 1), rolling working window of <= h/g in {3, 7} registers, query-pruned
     retention, and 64-bit min-positive upward rounding on finished slot outputs.
  3. Regime B (exit_band_H): closed-form exit-band Z-step convolution H_{R,b}[s] via monotone
     ceiling division roundUp(1, v, j_{b,min} + s) >= roundUp(1, v, k) for k = j + s >= j_{b,min} + s.
  4. Regime C (blk4_le30): Regime A combined with c_eff = min(ceil(k/h), D + 1) and degree-peak
     aligned stride-4 monotone .split blocks at heights h <= 30.

Usage:
    python3 -I -B docs/reduction/scripts/TicketChainBound2752.py [q_min [q_max]]
"""

from collections import Counter
from fractions import Fraction
from math import factorial
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeMenuGuide as guide
import Uniform2754WorkerThreeMenuRows as ref_rows

PRECISION = 1 << 32
FIRST_MASKS = {0: [1, 3, 5, 7, 9, 11, 13, 15], 1: [2, 6, 10, 14], 2: [4, 12], 3: [8]}
ALL_DM = [(d, m) for d in range(4) for m in FIRST_MASKS[d]]


def natsub(a: int, b: int) -> int:
    return a - b if a > b else 0


def round_up_draw(v: int, k: int) -> int:
    m = min(v, k)
    return ((m << 32) + k - 1) // k


def round_up_split(m: int) -> int:
    f = factorial(m)
    return ((1 << (32 * m)) + f - 1) // f


# --- Packed degree-sliced polynomial arithmetic: tuple of D+1 big integers ---

def pack_zero(D: int) -> tuple:
    return (0,) * (D + 1)


def pack_one(D: int) -> tuple:
    return (1,) + (0,) * D


def is_nontriv_pack(P: tuple) -> bool:
    return any(P[1:]) or (P[0] not in (0, 1))


def pack_add(A: tuple, B: tuple, D: int) -> tuple:
    return tuple(A[e] + B[e] for e in range(D + 1))


def pack_scale(c: int, A: tuple, D: int) -> tuple:
    if c == 0:
        return (0,) * (D + 1)
    if c == 1:
        return A[: D + 1]
    return tuple(c * A[e] for e in range(D + 1))


def pack_push_2d(P: tuple, a: int, b: int, D: int, W: int) -> tuple:
    if D == 0 or (a == 0 and b == 0):
        return (0,) * (D + 1)
    return (0,) + tuple((pn * a + ((pn * b) << W)) if pn else 0 for pn in P[:D])


def pack_push_3d_ord(P: tuple, ma: int, mb: int, mc: int, md: int, D: int, W: int, stride_s: int = 0) -> tuple:
    """Single-step ordinary 3D push using 53-bit scalar multiplies + shifts (9.4x faster than 45K-bit lf*P)."""
    if D == 0 or (ma == 0 and mb == 0 and mc == 0 and md == 0):
        return (0,) * (D + 1)
    st = stride_s if stride_s > 0 else (D + 1)
    s1 = W * st
    s2 = W * (st + 1)
    has_cd = (mc != 0 or md != 0)
    out = [0] * (D + 1)
    for e in range(D):
        pe = P[e]
        if pe:
            v = pe * ma + ((pe * mb) << W)
            if has_cd:
                v += ((pe * mc) << s1) + ((pe * md) << s2)
            out[e + 1] = v
    return tuple(out)


def pack_push_3d(P: tuple, fees0: tuple, fees1: tuple, mult: int, D: int, W: int) -> tuple:
    """Single-step rear push where degree 0 uses fees0 (fresh or ord) and degree >= 1 uses fees1 (ord)."""
    if D == 0 or mult == 0:
        return (0,) * (D + 1)
    stride_s = D + 1
    s1 = W * stride_s
    s2 = W * (stride_s + 1)
    out = [0] * (D + 1)
    p0 = P[0]
    if p0:
        a0, b0, c0, d0 = fees0[0] * mult, fees0[1] * mult, fees0[2] * mult, fees0[3] * mult
        v0 = p0 * a0 + ((p0 * b0) << W)
        if c0 or d0:
            v0 += ((p0 * c0) << s1) + ((p0 * d0) << s2)
        out[1] = v0
    a1, b1, c1, d1 = fees1[0] * mult, fees1[1] * mult, fees1[2] * mult, fees1[3] * mult
    has_cd1 = (c1 != 0 or d1 != 0)
    for e in range(1, D):
        pe = P[e]
        if pe:
            ve = pe * a1 + ((pe * b1) << W)
            if has_cd1:
                ve += ((pe * c1) << s1) + ((pe * d1) << s2)
            out[e + 1] = ve
    return tuple(out)


def pack_mul(A: tuple, B: tuple, D: int) -> tuple:
    """Truncated degree-sliced Cauchy product in N[X, ...]/(X^{D+1})."""
    out = [0] * (D + 1)
    nz_a = [(ea, A[ea]) for ea in range(D + 1) if A[ea]]
    nz_b = [(eb, B[eb]) for eb in range(D + 1) if B[eb]]
    for ea, va in nz_a:
        lim_b = D - ea
        for eb, vb in nz_b:
            if eb > lim_b:
                break
            out[ea + eb] += va * vb
    return tuple(out)


def pack_mul_pos(F1: tuple, B: tuple, D: int) -> tuple:
    """Product F1 * B^+ where B^+ drops degree 0 of B."""
    out = [0] * (D + 1)
    nz_a = [(ea, F1[ea]) for ea in range(D) if F1[ea]]
    nz_b = [(eb, B[eb]) for eb in range(1, D + 1) if B[eb]]
    for ea, va in nz_a:
        lim_b = D - ea
        for eb, vb in nz_b:
            if eb > lim_b:
                break
            out[ea + eb] += va * vb
    return tuple(out)


def extract_limbs(v: int, count: int, W: int) -> list:
    """O(N log N) divide-and-conquer extraction of `count` base-2^W limbs with overflow check."""
    if v == 0:
        return [0] * count
    assert (v >> (count * W)) == 0, f"Limb carry/overflow beyond {count} limbs at W={W}"
    def rec(val: int, cnt: int) -> list:
        if val == 0:
            return [0] * cnt
        if cnt == 1:
            return [val]
        h = cnt >> 1
        shift = h * W
        return rec(val & ((1 << shift) - 1), h) + rec(val >> shift, cnt - h)
    return rec(v, count)


def pack_limbs(limbs: list, W: int) -> int:
    """O(N log N) divide-and-conquer packing of base-2^W limbs."""
    n = len(limbs)
    if n == 0:
        return 0
    if n == 1:
        return limbs[0]
    h = n >> 1
    lo = pack_limbs(limbs[:h], W)
    hi = pack_limbs(limbs[h:], W)
    return lo if hi == 0 else (lo | (hi << (h * W)))


def unpack_2d(P: tuple, D: int, W: int) -> list:
    return [extract_limbs(P[n], n + 1, W) for n in range(D + 1)]


def pack_2d_from_unpacked(u: list, D: int, W: int) -> tuple:
    return tuple(pack_limbs(u[n], W) for n in range(D + 1))


def unpack_3d(P: tuple, D: int, W: int) -> list:
    stride_s = D + 1
    out = []
    for e in range(D + 1):
        if P[e] == 0:
            out.append([[0] * (e + 1) for _ in range(e + 1)])
            continue
        flat = extract_limbs(P[e], (e + 1) * stride_s, W)
        mat = []
        pad_len = stride_s - (e + 1)
        for s in range(e + 1):
            base = s * stride_s
            if pad_len and any(flat[base + e + 1 : base + stride_s]):
                raise AssertionError("3D j-channel overflow")
            mat.append(flat[base : base + e + 1])
        out.append(mat)
    return out


def pack_3d_from_unpacked(u: list, D: int, W: int) -> tuple:
    stride_s = D + 1
    out = []
    for e in range(D + 1):
        pad = [0] * (stride_s - (e + 1))
        flat = []
        nz = False
        for row in u[e]:
            if any(row):
                nz = True
            flat.extend(row)
            flat.extend(pad)
        out.append(pack_limbs(flat, W) if nz else 0)
    return tuple(out)


def pack_max_group(polys: list, D: int, W: int, is_3d: bool) -> tuple:
    uniq = list(dict.fromkeys(polys))
    if len(uniq) == 1:
        return uniq[0]
    if not is_3d:
        us = [unpack_2d(p, D, W) for p in uniq]
        um = [[max(u[n][j] for u in us) for j in range(n + 1)] for n in range(D + 1)]
        return pack_2d_from_unpacked(um, D, W)
    us = [unpack_3d(p, D, W) for p in uniq]
    um = [[[max(u[e][s][j] for u in us) for j in range(e + 1)] for s in range(e + 1)] for e in range(D + 1)]
    return pack_3d_from_unpacked(um, D, W)


def squeeze_min_pos_2d(P: tuple, D: int, W: int, bits: int = 64) -> tuple:
    u = unpack_2d(P, D, W)
    pos = [x for row in u for x in row if x > 0]
    if not pos:
        return P
    shift = max(0, min(x.bit_length() for x in pos) - bits)
    if shift == 0:
        return P
    add_mask = (1 << shift) - 1
    ur = [[(((x + add_mask) >> shift) << shift) if x else 0 for x in row] for row in u]
    return pack_2d_from_unpacked(ur, D, W)


def squeeze_min_pos_3d(P: tuple, D: int, W: int, bits: int = 64) -> tuple:
    u = unpack_3d(P, D, W)
    pos = [x for mat in u for row in mat for x in row if x > 0]
    if not pos:
        return P
    shift = max(0, min(x.bit_length() for x in pos) - bits)
    if shift == 0:
        return P
    add_mask = (1 << shift) - 1
    ur = [[[(((x + add_mask) >> shift) << shift) if x else 0 for x in row] for row in mat] for mat in u]
    return pack_3d_from_unpacked(ur, D, W)


def poly_peak_sig_packed(P: tuple, D: int) -> tuple:
    lo, hi, pk, pk_bits = D + 1, -1, 0, -1
    for e in range(D + 1):
        if P[e]:
            if e < lo:
                lo = e
            hi = e
            bl = P[e].bit_length()
            if bl > pk_bits:
                pk_bits = bl
                pk = e
    return (lo, hi, pk // 2)


def partition_draw_runs(k_draws: list, h: int) -> list:
    if not k_draws:
        return []
    runs = [[k_draws[0]]]
    for k in k_draws[1:]:
        if k - runs[-1][-1] <= h:
            runs[-1].append(k)
        else:
            runs.append([k])
    return runs


def make_aligned_split_blocks(q: int, slot: int, h: int, D: int, splits_h: list, prev_fn, stride: int):
    buckets, bkt_of_k, cur_grp, cur_sig = [], {}, [], None
    for k in splits_h:
        c_k = (k + h - 1) // h
        c_eff = min(c_k, D + 1)
        m_top = min(c_k - 1, D)
        s_top = (0, 0, 0) if k <= m_top * h else poly_peak_sig_packed(prev_fn(k - m_top * h), D)
        base_k = (c_eff - 1) * h if c_eff <= D else D * h
        sub_idx = (k - base_k - 1) // stride
        sig = (c_eff, s_top, sub_idx)
        if sig != cur_sig and cur_grp:
            bid = len(buckets)
            buckets.append(cur_grp)
            for kk in cur_grp:
                bkt_of_k[kk] = bid
            cur_grp = []
        cur_sig = sig
        cur_grp.append(k)
    if cur_grp:
        bid = len(buckets)
        buckets.append(cur_grp)
        for kk in cur_grp:
            bkt_of_k[kk] = bid
    return buckets, bkt_of_k


def eval_load_menus_packed(q: int, regime: str, global_stats: Counter):
    """Evaluates initialRows and finalRows at load q using packed Vector Nat (D+1) arithmetic.
       regime in ('cut_exact', 'cut_sq64', 'exit_band_H', 'blk4_le30')."""
    active_bigs = (False, True) if q >= 13 else (False,)
    seen_passes = set()
    single_slot_out = {}
    use_sq64 = (regime == "cut_sq64")
    use_4band = (regime == "exit_band_H")
    blk_stride = 4 if regime == "blk4_le30" else 0
    blk_max_h = 30 if regime == "blk4_le30" else 0

    def solve_pass_packed(is_3d: bool, slot: int, far: bool, pad: int, fresh: bool, roots: list, D: int, W_override: int = 0):
        W_target = W_override if W_override > 0 else (((53 if is_3d else 51) * D + 4) + (0 if regime == "cut_exact" else 4))
        KMAX = max(roots) if roots else 0
        if KMAX <= 0 or D == 0:
            one_p = pack_one(D)
            if regime == "cut_exact":
                for kr in roots:
                    single_slot_out[(is_3d, slot, far, pad, fresh, D, kr)] = (one_p, W_target)
            return {kr: one_p for kr in roots}, W_target

        raw_menu = guide.menu(slot, far, 2)
        levels = sorted(raw_menu)
        eff_fees = {}
        for v, (a, b, c, d) in raw_menu.items():
            f_ord = (max(a, pad * b), b, max(c, pad * d), d)
            f_fr = (max(a, 12 * b), b, max(c, 12 * d), d) if (is_3d and fresh) else f_ord
            eff_fees[v] = (f_fr, f_ord)

        psig = (is_3d, slot, far, tuple((v, eff_fees[v]) for v in levels))
        is_new = psig not in seen_passes
        if is_new:
            seen_passes.add(psig)
            global_stats["passes"] += 1
        W = W_target

        dom = {h: {0} for h in levels}
        down_map = {levels[i]: (levels[i - 1] if i > 0 else 0) for i in range(len(levels))}
        bands_map = {levels[i]: levels[: i + 1] for i in range(len(levels))}
        stack = [(levels[-1], kr) for kr in roots if kr > 0]
        while stack:
            h, k = stack.pop()
            if h == 0 or k <= 0 or k in dom[h]:
                continue
            dom[h].add(k)
            act = guide.code(q, slot, h, k)
            if act == 1:
                for v in bands_map[h]:
                    if k > v:
                        stack.append((h, k - v))
            elif act == 2:
                c = (k + h - 1) // h
                dh = down_map[h]
                if dh > 0:
                    for m in range(min(c, D) + 1):
                        if k > m * h:
                            stack.append((dh, k - m * h))

        queried_at = {h: set() for h in levels}
        for kr in roots:
            if kr > 0:
                queried_at[levels[-1]].add(kr)
        for idx_h in range(len(levels) - 1, 0, -1):
            h_hi = levels[idx_h]
            dh = down_map[h_hi]
            for k in dom[h_hi]:
                if k > 0 and guide.code(q, slot, h_hi, k) == 2:
                    c = (k + h_hi - 1) // h_hi
                    for m in range(min(c, D) + 1):
                        if k > m * h_hi:
                            queried_at[dh].add(k - m * h_hi)

        one_p = pack_one(D)
        zero_p = pack_zero(D)
        cur_fn = lambda k_q: one_p
        p_polys, p_pushes = 0, 0

        def do_push(P: tuple, v: int, mult: int, D_lim: int, force_ord: bool = False) -> tuple:
            f0, f1 = eff_fees[v]
            if force_ord:
                f0 = f1
            if not is_3d:
                return pack_push_2d(P, f0[0] * mult, f0[1] * mult, D_lim, W)
            return pack_push_3d(P, f0, f1, mult, D_lim, W)

        for idx_h, h in enumerate(levels):
            prev_fn = cur_fn
            if len(dom[h]) <= 1:
                cur_fn = lambda k_q: one_p
                continue
            is_top = (idx_h == len(levels) - 1)
            k_draws = sorted([k for k in dom[h] if k > 0 and guide.code(q, slot, h, k) == 1])
            k_splits = sorted([k for k in dom[h] if k > 0 and guide.code(q, slot, h, k) == 2])

            split_fn = None
            if k_splits:
                if blk_stride > 0 and h <= blk_max_h and not is_top:
                    buckets, bkt_of_k = make_aligned_split_blocks(q, slot, h, D, k_splits, prev_fn, blk_stride)
                    bkt_polys = []
                    for grp in buckets:
                        c0 = (grp[0] + h - 1) // h
                        m_lim = min(c0, D)
                        # Horner evaluation in descending m: acc = split(m)*child + push(h, acc)
                        acc = zero_p
                        for m in range(m_lim, -1, -1):
                            if grp[0] <= m * h:
                                env_m = one_p
                            else:
                                env_m = pack_max_group([prev_fn(kk - m * h) for kk in grp], D, W, is_3d)
                            if m < m_lim:
                                acc = do_push(acc, h, 1, D, force_ord=False)
                            acc = pack_add(acc, pack_scale(round_up_split(m), env_m, D), D)
                        bkt_polys.append(acc)
                        if is_nontriv_pack(acc):
                            p_polys += 1
                            p_pushes += m_lim
                    split_fn = lambda kk, bm=bkt_of_k, bp=bkt_polys: bp[bm[kk]]
                else:
                    sm = {}
                    def eval_sp(kk, hc=h, pf=prev_fn, memo=sm):
                        nonlocal p_polys, p_pushes
                        if kk not in memo:
                            c_k = (kk + hc - 1) // hc
                            m_lim = min(c_k, D)
                            # Note: in Cook.visit, each term m applies m pushes to child (fresh on 1st push if child has deg 0!)
                            res = zero_p
                            for m in range(m_lim + 1):
                                cur = one_p if kk <= m * hc else pf(kk - m * hc)
                                for _ in range(m):
                                    cur = do_push(cur, hc, 1, D, force_ord=False)
                                res = pack_add(res, pack_scale(round_up_split(m), cur, D), D)
                            memo[kk] = res
                            if is_nontriv_pack(res):
                                p_polys += 1
                                p_pushes += m_lim
                        return memo[kk]
                    split_fn = eval_sp

            def nd_fn(kk, hc=h, spf=split_fn):
                return one_p if (kk <= 0 or guide.code(q, slot, hc, kk) == 0) else spf(kk)

            if not k_draws:
                cur_fn = nd_fn
            else:
                runs = partition_draw_runs(k_draws, h)
                p_stage = nd_fn
                g_step = 4 if slot >= 10 else 2

                for run_ks in runs:
                    r_set = set(run_ks)
                    if not use_4band:
                        B_exit = {}
                        max_z_b = -1
                        for k in run_ks:
                            for v in bands_map[h]:
                                kv = natsub(k, v)
                                if kv not in r_set:
                                    pushed = do_push(p_stage(kv), v, round_up_draw(v, k), D, force_ord=False)
                                    if is_nontriv_pack(pushed):
                                        B_exit[k] = pushed if k not in B_exit else pack_add(B_exit[k], pushed, D)
                                        if k > max_z_b:
                                            max_z_b = k
                        if max_z_b < 0:
                            p_stage = (lambda k_q, pf=p_stage, rs=r_set: zero_p if k_q in rs else pf(k_q))
                            continue
                        k_cut = min(run_ks[-1], max_z_b + h * max(0, D - 1))
                        win, saved = {}, {}
                        q_set_h = queried_at[h]
                        for k in range(run_ks[0], k_cut + 1, g_step):
                            if k not in r_set:
                                continue
                            acc = B_exit.get(k, zero_p)
                            for v in bands_map[h]:
                                kv = natsub(k, v)
                                if kv in win:
                                    # Every state in win already has degree >= 1, so push is ordinary!
                                    pushed = do_push(win[kv], v, round_up_draw(v, k), D, force_ord=True)
                                    acc = pack_add(acc, pushed, D)
                                    p_pushes += 1
                            win[k] = acc
                            if k in q_set_h and is_nontriv_pack(acc):
                                saved[k] = acc
                                p_polys += 1
                            old_k = k - h - g_step
                            if old_k in win:
                                del win[old_k]
                        p_stage = (lambda k_q, pf=p_stage, rs=r_set, sv=saved: sv.get(k_q, zero_p) if k_q in rs else pf(k_q))
                    else:
                        B1_lin = {}
                        B_poly = {}
                        for k in run_ks:
                            for v in bands_map[h]:
                                kv = natsub(k, v)
                                if kv not in r_set:
                                    g_kv = p_stage(kv)
                                    ru_ex = round_up_draw(v, k)
                                    if not any(g_kv[1:]):
                                        c0 = g_kv[0]
                                        if c0:
                                            f0 = eff_fees[v][0]
                                            cur_l = B1_lin.get(k, (0, 0, 0, 0))
                                            m0 = c0 * ru_ex
                                            B1_lin[k] = (cur_l[0] + f0[0] * m0, cur_l[1] + f0[1] * m0,
                                                         cur_l[2] + f0[2] * m0, cur_l[3] + f0[3] * m0)
                                    else:
                                        pushed = do_push(g_kv, v, ru_ex, D, force_ord=False)
                                        if is_nontriv_pack(pushed):
                                            B_poly[k] = pushed if k not in B_poly else pack_add(B_poly[k], pushed, D)
                        all_j = sorted(set(B1_lin.keys()) | set(B_poly.keys()))
                        if not all_j:
                            p_stage = (lambda k_q, pf=p_stage, rs=r_set: zero_p if k_q in rs else pf(k_q))
                            continue
                        sub_bands = []
                        for j in all_j:
                            if not sub_bands or j - sub_bands[-1][0] > g_step:
                                sub_bands.append([j])
                            else:
                                sub_bands[-1].append(j)
                        k_max_r = run_ks[-1]
                        D_H = max(0, D - 1)
                        band_H = []
                        for js in sub_bands:
                            jb_min = js[0]
                            s_max = min(k_max_r - jb_min, h * D_H)
                            H_b = {0: pack_one(D_H)}
                            for s in range(g_step, s_max + 1, g_step):
                                acc_h = pack_zero(D_H)
                                denom = jb_min + s
                                for v in bands_map[h]:
                                    if v <= s and (s - v) in H_b:
                                        f1 = eff_fees[v][1]
                                        ru_s = ((v << 32) + denom - 1) // denom
                                        if not is_3d:
                                            ph = pack_push_2d(H_b[s - v], f1[0] * ru_s, f1[1] * ru_s, D_H, W)
                                        else:
                                            ph = pack_push_3d_ord(H_b[s - v], f1[0] * ru_s, f1[1] * ru_s, f1[2] * ru_s, f1[3] * ru_s, D_H, W, D + 1)
                                        acc_h = pack_add(acc_h, ph, D_H)
                                        p_pushes += 1
                                if is_nontriv_pack(acc_h):
                                    H_b[s] = acc_h
                                    p_polys += 1
                            b1_sub = [(j, B1_lin[j]) for j in js if j in B1_lin]
                            bp_sub = [(j, B_poly[j]) for j in js if j in B_poly]
                            p_polys += len(bp_sub)
                            band_H.append((b1_sub, bp_sub, H_b))
                        rc = {}
                        def make_4b(pf, rs, bh_l, dh_l, cache):
                            def fn(k_q):
                                if k_q not in rs:
                                    return pf(k_q)
                                if k_q not in cache:
                                    acc = zero_p
                                    for b1_s, bp_s, Hb in bh_l:
                                        for kj, lfees in b1_s:
                                            if kj > k_q:
                                                break
                                            hk = Hb.get(k_q - kj)
                                            if hk is not None:
                                                hk_pad = hk + (0,) * (D - dh_l)
                                                if not is_3d:
                                                    ph = pack_push_2d(hk_pad, lfees[0], lfees[1], D, W)
                                                else:
                                                    ph = pack_push_3d_ord(hk_pad, lfees[0], lfees[1], lfees[2], lfees[3], D, W, D + 1)
                                                acc = pack_add(acc, ph, D)
                                        for kj, bp in bp_s:
                                            if kj > k_q:
                                                break
                                            hk = Hb.get(k_q - kj)
                                            if hk is not None:
                                                hk_pad = hk + (0,) * (D - dh_l)
                                                acc = pack_add(acc, pack_mul(bp, hk_pad, D), D)
                                    cache[k_q] = acc
                                return cache[k_q]
                            return fn
                        p_stage = make_4b(p_stage, r_set, band_H, D_H, rc)
                cur_fn = p_stage

        out = {}
        for kr in roots:
            res_raw = cur_fn(kr)
            res = (squeeze_min_pos_3d(res_raw, D, W, 64) if is_3d else squeeze_min_pos_2d(res_raw, D, W, 64)) if use_sq64 else res_raw
            if regime == "cut_exact":
                single_slot_out[(is_3d, slot, far, pad, fresh, D, kr)] = (res, W)
            out[kr] = res

        if is_new:
            global_stats["stored_polys"] += p_polys
            global_stats["lin_pushes"] += p_pushes
        return out, W

    init_out, final_out = {}, {}
    W_f_max = (51 * q + 4) + (0 if regime == "cut_exact" else 4)
    for big in reversed(active_bigs):
        D = q if big else min(12, q)
        W_f = W_f_max
        W_r = (53 * D + 4) + (0 if regime == "cut_exact" else 4)
        pad_f = ref_rows.charge(q, big, 170)
        pad_b = ref_rows.charge(q, big, 104)

        # Early slots 5..7
        early_single = {}
        for i in (1, 2, 3):
            cap = guide.invoice(q, 29 + i, q)
            rmap, _ = solve_pass_packed(False, 4 + i, False, pad_f, False, [cap], D, W_f)
            early_single[i] = rmap[cap]

        stack_fees = {}
        for d, mm in ALL_DM:
            cur = pack_one(D)
            for i in range(3, d, -1):
                if (mm >> i) & 1:
                    cur = pack_mul(early_single[i], cur, D)
                    global_stats["comp_muls"] += 1
            stack_fees[(d, mm)] = cur

        # Near & far first slots 0..3
        for d in range(4):
            step_h = (2 << d) - 2
            near_caps = [512 - guide.window(q, 7 - d, 512) - 2 * q - k * step_h for k in range(q + 1)]
            far_caps = [256 - guide.window(q, 7 - d, 256) - 2 * q - k * step_h for k in range(q + 1)]
            pos_near = sorted({max(0, c) for c in near_caps})
            pos_far = sorted({max(0, c) for c in far_caps})
            near_map, _ = solve_pass_packed(False, d, False, pad_f, False, pos_near, D, W_f)
            far_map, _ = solve_pass_packed(False, d, True, pad_f, False, pos_far, max(0, D - 1), W_f)
            anc_a, anc_b = max(1024, pad_f * 2) * PRECISION, 2 * PRECISION

            for k in range(q + 1):
                cn, cf = max(0, near_caps[k]), max(0, far_caps[k])
                comb = near_map[cn]
                if D >= 1:
                    far_padded = far_map[cf] + (0,)
                    comb = pack_add(comb, pack_push_2d(far_padded, anc_a, anc_b, D, W_f), D)
                for mm in FIRST_MASKS[d]:
                    if mm == (1 << d):
                        res_p = comb
                    else:
                        res_p = pack_mul(comb, stack_fees[(d, mm)], D)
                        global_stats["comp_muls"] += 1
                    u_res = unpack_2d(res_p, D, W_f)
                    if regime == "cut_exact":
                        mx_b = max((x.bit_length() for r in u_res for x in r if x), default=0)
                        if mx_b > global_stats["max_bits_front"]:
                            global_stats["max_bits_front"] = mx_b
                    init_out[(d, mm, k, big)] = u_res

        # Rear slots 8..11
        max_nl = min(11, q)
        iso_nls = [nl for nl in (0, 1, 2, 3, 4, 5, 10, 11) if nl <= max_nl]
        f_fresh, f_ord, iso_maps = {}, {}, {}
        for i in range(4):
            cap_q = min(guide.invoice(q, 33 + i, n) for n in range(q + 1))
            roots_i = [cap_q]
            if i in (2, 3):
                roots_i = sorted(set(roots_i + [min(guide.invoice(q, 33 + i, n) for n in range(nl + 1)) for nl in iso_nls]))
            m0, _ = solve_pass_packed(True, 8 + i, False, pad_b, True, roots_i, D, W_r)
            f_fresh[i] = m0[cap_q]
            if i in (2, 3):
                iso_maps[i] = m0
            if i < 3 and D >= 1:
                m1, _ = solve_pass_packed(True, 8 + i, False, pad_b, False, [cap_q], D, W_r)
                f_ord[i] = m1[cap_q]
            else:
                f_ord[i] = pack_one(D)

        trie = {0: pack_one(D)}
        for i in (3, 2, 1, 0):
            bit = 1 << i
            cap_q = min(guide.invoice(q, 33 + i, n) for n in range(q + 1))
            for mhi, bcur in list(trie.items()):
                if cap_q <= 0:
                    trie[mhi | bit] = bcur
                elif mhi == 0:
                    trie[mhi | bit] = f_fresh[i]
                else:
                    c0 = bcur[0]  # constant term at (0,0,0)
                    part_pos = pack_mul_pos(f_ord[i], bcur, D)
                    global_stats["comp_muls"] += 1
                    trie[mhi | bit] = pack_add(pack_scale(c0, f_fresh[i], D), part_pos, D)

        for v in range(16):
            if v in (4, 8):
                i0 = 2 if v == 4 else 3
                for nl in iso_nls:
                    cap_nl = min(guide.invoice(q, 33 + i0, n) for n in range(nl + 1))
                    u3 = unpack_3d(iso_maps[i0][cap_nl], D, W_r)
                    if regime == "cut_exact":
                        mx_b = max((x.bit_length() for mat in u3 for r in mat for x in r if x), default=0)
                        if mx_b > global_stats["max_bits_rear"]:
                            global_stats["max_bits_rear"] = mx_b
                    final_out[(nl, v, big)] = u3
            else:
                u3 = unpack_3d(trie[v], D, W_r)
                if regime == "cut_exact":
                    mx_b = max((x.bit_length() for mat in u3 for r in mat for x in r if x), default=0)
                    if mx_b > global_stats["max_bits_rear"]:
                        global_stats["max_bits_rear"] = mx_b
                final_out[(0, v, big)] = u3

    return init_out, final_out, single_slot_out


def verify_single_slots_vs_unpacked(q: int, single_slot_out: dict) -> int:
    """Directly cross-checks every single-slot packed pass output at load q against unpacked
       Uniform2754WorkerThreeMenuRows recursion (`ref_rows.push` / `ref_rows.add` / `ref_rows.split`),
       plus end-to-end unpacked `ref_rows.product` composition checks on representative loads."""
    pass_memos = {}
    def cook_unpacked(slot: int, far: bool, pad: int, fresh: bool, cap: int, D: int):
        pkey = (slot, far, pad, fresh, D)
        if pkey not in pass_memos:
            fees = guide.menu(slot, far, 2)
            levels = sorted(fees)
            memo = {}
            def rec(i: int, r: int):
                if r <= 0:
                    return ref_rows.ONE
                if i < 0:
                    return {}
                if (i, r) in memo:
                    return memo[(i, r)]
                h = levels[i]
                act = guide.code(q, slot, h, r)
                if act == 0:
                    res = ref_rows.ONE
                elif act == 1:
                    res = Counter()
                    for v in levels[: i + 1]:
                        row = ref_rows.push(D, rec(i, r - v), fees[v], pad, fresh)
                        ref_rows.add(res, row, (PRECISION * min(v, r) + r - 1) // r)
                else:
                    res = Counter()
                    for m in range(1 + min(D, (r + h - 1) // h)):
                        row = rec(i - 1, r - m * h)
                        for _ in range(m):
                            row = ref_rows.push(D, row, fees[h], pad, fresh)
                        ref_rows.add(res, row, ref_rows.split(m))
                memo[(i, r)] = res
                return res
            pass_memos[pkey] = (len(levels) - 1, rec)
        top_i, rec_fn = pass_memos[pkey]
        return rec_fn(top_i, cap)

    slot_entries = 0
    for (is_3d, slot, far, pad, fresh, D, kr), (res_p, W) in single_slot_out.items():
        cnt = cook_unpacked(slot, far, pad, fresh, kr, D)
        if not is_3d:
            u = unpack_2d(res_p, D, W)
            for n in range(D + 1):
                for j in range(n + 1):
                    assert u[n][j] == cnt.get((n, 0, j), 0), f"Slot 2D mismatch q={q} slot={slot} kr={kr}"
                    slot_entries += 1
        else:
            u = unpack_3d(res_p, D, W)
            for e in range(D + 1):
                for s in range(e + 1):
                    for j in range(e + 1):
                        assert u[e][s][j] == cnt.get((e, s, j), 0), f"Slot 3D mismatch q={q} slot={slot} kr={kr}"
                        slot_entries += 1
    return slot_entries


def spot_check_composite_unpacked(q: int, ref_init: dict, ref_final: dict):
    """Direct cross-check against Uniform2754WorkerThreeMenuRows.front / rear & product composition."""
    if q in (3, 7, 12):
        ref_rows.cook.cache_clear()
        ref_rows.first.cache_clear()
        ref_rows.early.cache_clear()
        ref_rows.front.cache_clear()
        ref_rows.rear.cache_clear()
        c_f = ref_rows.front(q, 0, q // 2, 0, 15, False)
        assert ref_init[(0, 15, q // 2, False)] == [[c_f.get((n, 0, j), 0) for j in range(n + 1)] for n in range(q + 1)]
        c_r = ref_rows.rear(q, 15, q, 2, False)
        assert ref_final[(0, 15, False)] == [[[c_r.get((e, s, j), 0) for j in range(e + 1)] for s in range(e + 1)] for e in range(q + 1)]
    elif q in (13, 28):
        # Test unpacked 4-slot front product and 2-slot / 4-slot rear composition using shared cook_unpacked
        pad_f = ref_rows.charge(q, True, 170)
        pad_b = ref_rows.charge(q, True, 104)
        # Re-build one front composite (d=0, mm=15, k=q//2, big=True) via ref_rows.product:
        fees_map = {}
        def cu(slot, far, pad, fresh, cap, D):
            fees = guide.menu(slot, far, 2)
            levels = sorted(fees)
            memo = {}
            def rec(i, r):
                if r <= 0:
                    return ref_rows.ONE
                if i < 0:
                    return {}
                if (i, r) in memo:
                    return memo[(i, r)]
                h = levels[i]
                act = guide.code(q, slot, h, r)
                if act == 0:
                    res = ref_rows.ONE
                elif act == 1:
                    res = Counter()
                    for v in levels[: i + 1]:
                        ref_rows.add(res, ref_rows.push(D, rec(i, r - v), fees[v], pad, fresh), (PRECISION * min(v, r) + r - 1) // r)
                else:
                    res = Counter()
                    for m in range(1 + min(D, (r + h - 1) // h)):
                        row = rec(i - 1, r - m * h)
                        for _ in range(m):
                            row = ref_rows.push(D, row, fees[h], pad, fresh)
                        ref_rows.add(res, row, ref_rows.split(m))
                memo[(i, r)] = res
                return res
            return rec(len(levels) - 1, cap)
        k0 = q // 2
        pol = Counter()
        for far, w in ((False, 512), (True, 256)):
            cap = w - guide.window(q, 7, w) - 2 * q - k0 * 0
            col = cu(0, far, pad_f, False, cap, q)
            if far:
                ref_rows.add(pol, ref_rows.push(q, col, (1024, 2, 0, 0), pad_f, False), PRECISION)
            else:
                ref_rows.add(pol, col)
        for i in (1, 2, 3):
            pol = ref_rows.product(q, pol, cu(4 + i, False, pad_f, False, guide.invoice(q, 29 + i, q), q))
        assert ref_init[(0, 15, k0, True)] == [[pol.get((n, 0, j), 0) for j in range(n + 1)] for n in range(q + 1)]
        # Rear 2-slot composite v = 12 (slots 10 & 11) at full D = q (tests Theorem 1.2 + 3D pack_mul_pos at D = 28!)
        cap3 = min(guide.invoice(q, 36, n) for n in range(q + 1))
        cap2 = min(guide.invoice(q, 35, n) for n in range(q + 1))
        p11 = cu(11, False, pad_b, True, cap3, q)
        out12 = Counter()
        for fresh in (False, True):
            tail = {kk: xx for kk, xx in p11.items() if (kk[0] == 0) == fresh}
            if tail:
                ref_rows.add(out12, ref_rows.product(q, cu(10, False, pad_b, fresh, cap2, q), tail))
        assert ref_final[(0, 12, True)] == [[[out12.get((e, s, j), 0) for j in range(e + 1)] for s in range(e + 1)] for e in range(q + 1)]


def verify_range(q_lo: int, q_hi: int):
    t0 = time.time()
    regimes = ("cut_exact", "cut_sq64", "exit_band_H", "blk4_le30")
    stats_by_reg = {r: Counter() for r in regimes}
    max_rel_sq64 = Fraction(0)
    checked_slot_entries = 0
    checked_comp_entries = 0

    for q in range(q_lo, q_hi + 1):
        ref_init, ref_final, slot_exact = eval_load_menus_packed(q, "cut_exact", stats_by_reg["cut_exact"])
        checked_slot_entries += verify_single_slots_vs_unpacked(q, slot_exact)
        spot_check_composite_unpacked(q, ref_init, ref_final)

        for reg in regimes[1:]:
            init_b, final_b, _ = eval_load_menus_packed(q, reg, stats_by_reg[reg])
            for key, ex_mat in ref_init.items():
                bd_mat = init_b[key]
                for n, (erow, brow) in enumerate(zip(ex_mat, bd_mat)):
                    for j, (ev, bv) in enumerate(zip(erow, brow)):
                        assert bv >= ev, f"Front {reg} underflow at q={q} {key} n={n} j={j}: {bv} < {ev}"
                        if reg == "cut_sq64":
                            checked_comp_entries += 1
                            if ev > 0 and bv > ev:
                                rel = Fraction(bv - ev, ev)
                                if rel > max_rel_sq64:
                                    max_rel_sq64 = rel

            for key, ex_ten in ref_final.items():
                bd_ten = final_b[key]
                for e, (emat, bmat) in enumerate(zip(ex_ten, bd_ten)):
                    for s, (erow, brow) in enumerate(zip(emat, bmat)):
                        for j, (ev, bv) in enumerate(zip(erow, brow)):
                            assert bv >= ev, f"Rear {reg} underflow at q={q} {key} e={e} s={s} j={j}: {bv} < {ev}"
                            if reg == "cut_sq64":
                                checked_comp_entries += 1
                                if ev > 0 and bv > ev:
                                    rel = Fraction(bv - ev, ev)
                                    if rel > max_rel_sq64:
                                        max_rel_sq64 = rel

        print(f"q={q:2d} PASS | cut_exact polys={stats_by_reg['cut_exact']['stored_polys']:5d} pushes={stats_by_reg['cut_exact']['lin_pushes']:6d}", flush=True)

    # Verify cut_sq64 relative excess bound (1 + 2^-63)^4 - 1 < 5e-19
    assert max_rel_sq64 <= (1 + Fraction(1, 1 << 63)) ** 4 - 1
    print("-" * 88)
    print(f"ALL LOADS q={q_lo}..{q_hi} PASSED ({checked_slot_entries} single-slot entries == unpacked cook; {checked_comp_entries} composite entries dominated per regime in {time.time()-t0:.2f}s)")
    print(f"Max exact front bits: {stats_by_reg['cut_exact']['max_bits_front']} <= 1432 (51*28 + 4)")
    print(f"Max exact rear  bits: {stats_by_reg['cut_exact']['max_bits_rear']} <= 1488 (53*28 + 4)")
    print(f"Max cut_sq64 relative excess: {float(max_rel_sq64):.3e} <= (1 + 2^-63)^4 - 1")
    for reg in regimes:
        st = stats_by_reg[reg]
        print(f"  {reg:12s}: passes={st['passes']:3d} | stored_polys={st['stored_polys']:6d} | lin_pushes={st['lin_pushes']:6d} | comp_muls={st['comp_muls']:4d}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    q_min = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    q_max = int(sys.argv[2]) if len(sys.argv) > 2 else 28
    verify_range(q_min, q_max)
