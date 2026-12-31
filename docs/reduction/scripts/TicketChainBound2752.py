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
    python3 -I -B docs/reduction/scripts/TicketChainBound2752.py --table
    python3 -I -B docs/reduction/scripts/TicketChainBound2752.py [q_min [q_max]]
"""

from collections import Counter
from fractions import Fraction
import math
from math import comb, factorial, perm
from pathlib import Path
import re
import sys
import time

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
sys.path.insert(0, str(SCRIPT_DIR))
import Uniform2754WorkerThreeMenuGuide as guide
import Uniform2754WorkerThreeMenuRows as ref_rows
import Uniform2754WorkerThreeMoments as moments
import Uniform2754WorkerThreeRetainSat2752 as sat

PRECISION = 1 << 32
TOL_P = PRECISION + 512
UNIT_BITS = 500
PAIR_TICKS = [
    0, 0, 3, 109, 1578, 12903, 71114,
    291440, 946153, 2498303, 5658299, 11349173, 19927491, 32503332,
    46030442, 58519961, 68676181, 79398964, 84768161, 89528251, 89596323,
    87257178, 75469872, 67723844, 62141866, 47309931, 50051291, 36841554,
]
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
    if P[0] > 0 and P[0].bit_length() <= bits:
        return P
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
    if P[0] > 0 and P[0].bit_length() <= bits:
        return P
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

        u3_cache = {}
        def get_u3(p_tup):
            res_u = u3_cache.get(p_tup)
            if res_u is None:
                res_u = unpack_3d(p_tup, D, W_r)
                u3_cache[p_tup] = res_u
            return res_u

        for v in range(16):
            if v in (4, 8):
                i0 = 2 if v == 4 else 3
                for nl in iso_nls:
                    cap_nl = min(guide.invoice(q, 33 + i0, n) for n in range(nl + 1))
                    u3 = get_u3(iso_maps[i0][cap_nl])
                    if regime == "cut_exact":
                        mx_b = max((x.bit_length() for mat in u3 for r in mat for x in r if x), default=0)
                        if mx_b > global_stats["max_bits_rear"]:
                            global_stats["max_bits_rear"] = mx_b
                    final_out[(nl, v, big)] = u3
            else:
                u3 = get_u3(trie[v])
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
        lim = 1 << W
        if not is_3d:
            u_ref = []
            for n in range(D + 1):
                row = [cnt.get((n, 0, j), 0) for j in range(n + 1)]
                assert all(0 <= x < lim for x in row), f"2D limb overflow q={q} slot={slot}"
                u_ref.append(row)
                slot_entries += n + 1
            assert pack_2d_from_unpacked(u_ref, D, W) == res_p, f"Slot 2D mismatch q={q} slot={slot} kr={kr}"
        else:
            u_ref = []
            for e in range(D + 1):
                mat = []
                for s in range(e + 1):
                    row = [cnt.get((e, s, j), 0) for j in range(e + 1)]
                    assert all(0 <= x < lim for x in row), f"3D limb overflow q={q} slot={slot}"
                    mat.append(row)
                    slot_entries += e + 1
                u_ref.append(mat)
            assert pack_3d_from_unpacked(u_ref, D, W) == res_p, f"Slot 3D mismatch q={q} slot={slot} kr={kr}"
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

        # Fast-check whether 64-bit min-pos squeeze leaves every single-slot output unchanged at load q
        sq64_unchanged = True
        for (is_3d, _sl, _far, _pad, _fr, D_s, _kr), (res_p, W_s) in slot_exact.items():
            sq_p = squeeze_min_pos_3d(res_p, D_s, W_s, 64) if is_3d else squeeze_min_pos_2d(res_p, D_s, W_s, 64)
            if sq_p != res_p:
                sq64_unchanged = False
                break

        for reg in regimes[1:]:
            if reg == "cut_sq64" and sq64_unchanged:
                init_b, final_b = ref_init, ref_final
                for k_st in ("passes", "stored_polys", "lin_pushes", "comp_muls"):
                    stats_by_reg["cut_sq64"][k_st] = stats_by_reg["cut_exact"][k_st]
                for ex_mat in ref_init.values():
                    checked_comp_entries += sum(len(r) for r in ex_mat)
                for ex_ten in ref_final.values():
                    checked_comp_entries += sum(len(r) for mat in ex_ten for r in mat)
                continue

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


# --- Self-contained Section 4 commonPairRowP intPrices reproduction (zero external deps) ---

def ceil_div(num: int, den: int) -> int:
    return 0 if num <= 0 else (num + den - 1) // den


def last_key_rear(nl: int, v: int) -> tuple:
    if v in (4, 8):
        bnd = nl if nl <= 5 else (6 if nl == 10 else 7)
        spec = bin(bnd & 7).count("1") + (1 if (v & 8) else 0)
        return (1, spec) if (nl <= 5 or nl in (10, 11)) else (nl + 2, spec)
    return (0, bin(v).count("1"))


def load_outer_constants_repo():
    pooled_text = (REPO_ROOT / "src/Alias29Pooled.lean").read_text()
    banks = {}
    for k in (0, 1, 2):
        m = re.search(rf"if k = {k} then \[([0-9,\s]+)\]", pooled_text)
        assert m, k
        banks[k] = [int(x.strip()) for x in m.group(1).split(",")]
        assert len(banks[k]) == 99

    N = [512, 992, 512, 412]
    deep = [512, 960, 512, 312]
    npos = [
        (1 << 18) * (deep[1] * deep[3]),
        (1 << 18) * (deep[1] * (N[3] - deep[3]) + (N[1] - deep[1]) * deep[3]),
        (1 << 18) * ((N[1] - deep[1]) * (N[3] - deep[3])),
    ]
    base = 39 * 135 * (255 ** 3)
    q2 = (1 << 62) // (255 ** 6)
    acc = Fraction((1 << 81) * base * (255 ** 12) * (q2 * 4002), 1 << 256)
    scale = acc * (1 << 127)
    z1 = 5 * deep[1] + 6 * (N[1] - deep[1])
    z3 = 5 * deep[3] + 6 * (N[3] - deep[3])
    z_tot = (1 << 18) * z1 * z3
    zm = z_tot - (36 * 614407 + 512 * 36 * 82 + 512 * z1 * 6 * 2)
    slots = [Fraction(745, 29), Fraction(820, 29), Fraction(828, 29)]
    unit_cap = [scale * (slots[k] / zm) for k in range(3)]

    def common_price(k: int, t: int) -> Fraction:
        return Fraction(npos[k] * banks[k][t + 1], 1 << 200)

    return common_price, unit_cap


def build_lane_tables_repo():
    alpha_text = (REPO_ROOT / "src/Alias29Alphabet.lean").read_text()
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
        m_len = cap + 2
        grid = [[[[0] * m_len for _ in range(m_len)] for _ in range(m_len)] for _ in range(m_len)]
        for a in range(rad):
            w = (blob >> (16 * a)) & 0xFFFF
            d0, d1, d2, d3 = w & 0xF, (w >> 4) & 0xF, (w >> 8) & 0xF, (w >> 12) & 0xF
            words.append((d0, d1, d2, d3))
            grid[d0 + 1][d1 + 1][d2 + 1][d3 + 1] += 1
        for dim in range(4):
            s0, s1, s2, s3 = (1 if dim == 0 else 0), (1 if dim == 1 else 0), (1 if dim == 2 else 0), (1 if dim == 3 else 0)
            for i0 in range(s0, m_len):
                for i1 in range(s1, m_len):
                    for i2 in range(s2, m_len):
                        for i3 in range(s3, m_len):
                            grid[i0][i1][i2][i3] += grid[i0 - s0][i1 - s1][i2 - s2][i3 - s3]
        vecs[b_key] = (rad, cap, words)
        cdfs[b_key] = grid

    def quick_cat(u: int, b_key: int, n_val: int):
        _rad, cap, words = vecs[b_key]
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

    inv_u500 = 1.0 / float(1 << UNIT_BITS)

    def build_A_empty(sc0, sc2, rad: int, t_zero_only=False):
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
                    arr0, arr2 = c0[k][n - t][t], c2[k][n - t][t]
                    row_t = []
                    for j in range(k + n + 1):
                        z0 = ceil_div((arr0[j] << UNIT_BITS) if arr0[j] > 0 else 0, d_sc)
                        if j == k + n:
                            z1 = 0
                        else:
                            diff = arr2[j] - arr0[j]
                            z1 = ceil_div((diff << UNIT_BITS) if diff > 0 else 0, d_sc * 2)
                        row_t.append((float(z0) * inv_u500, float(z1) * inv_u500))
                    row_n.append(row_t)
                row_k.append(row_n)
            tbl.append(row_k)
        return tbl

    F_b0 = build_A_empty(
        build_slot_coeffs(quick_cat(16, 0, 0), t_zero_only=True),
        build_slot_coeffs(quick_cat(16, 0, 2), t_zero_only=True),
        255, t_zero_only=True,
    )
    F_b1 = [
        build_A_empty(
            build_slot_coeffs(quick_cat(u, 1, 0), t_zero_only=True),
            build_slot_coeffs(quick_cat(u, 1, 2), t_zero_only=True),
            255, t_zero_only=True,
        )
        for u in (16, 32, 64)
    ]
    sc7_0 = build_slot_coeffs(quick_cat(16, 7, 0))
    sc7_2 = build_slot_coeffs(quick_cat(16, 7, 2))
    F_b26 = build_A_empty(sc7_0, sc7_2, 1445)

    rad7 = 1445
    p7_k = [(16 * rad7) ** k for k in range(29)]
    p7_n = [(16 * rad7 * 4096) ** n for n in range(26)]
    A7_f = {m: [] for m in range(1, 16)}
    for m in range(1, 16):
        cm0, cm2 = mix_slot_coeffs(sc7_0, m), mix_slot_coeffs(sc7_2, m)
        for k in range(29):
            rk = []
            for n in range(min(25, 28 - k) + 1):
                d_sc = p7_k[k] * p7_n[n] * rad7
                rn = [0] * (k + n + 1)
                for t in range(n + 1):
                    arr0, arr2 = cm0[k][n - t][t], cm2[k][n - t][t]
                    for j in range(k + n + 1):
                        z0 = ceil_div((arr0[j] << UNIT_BITS) if arr0[j] > 0 else 0, d_sc)
                        z1 = 0 if j == k + n else ceil_div(((arr2[j] - arr0[j]) << UNIT_BITS) if arr2[j] > arr0[j] else 0, d_sc * 2)
                        if z0 + z1 > rn[j]:
                            rn[j] = z0 + z1
                rk.append([float(x) * inv_u500 for x in rn])
            A7_f[m].append(rk)

    sc8_1 = build_slot_coeffs(quick_cat(16, 8, 1))
    rad8 = 2025
    p8_j = [(16 * rad8) ** j for j in range(29)]
    p8_b = [(16 * rad8 * 4096) ** b for b in range(26)]
    D8_f = {v: [] for v in range(16)}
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
                rj.append([float(x) * inv_u500 for x in rb])
            D8_f[v].append(rj)

    return F_b0, F_b1, F_b26, A7_f, D8_f


def eval_menus_scaled_float(q: int, regime: str):
    """Evaluates initialRows / 2^(42*a) and finalRows / 2^(42*e + 11*s) across ALL allowed (nl, v)
       (both reachable iso_nls and unfiltered 6..9) for Section 4 commonPairRowP reproduction."""
    active_bigs = (False, True) if q >= 13 else (False,)
    use_sq64 = (regime == "cut_sq64")
    use_4band = (regime == "exit_band_H")
    blk_stride = 4 if regime == "blk4_le30" else 0
    blk_max_h = 30 if regime == "blk4_le30" else 0
    sc42 = float(1 << 42)
    sc53 = float(1 << 53)
    rf_sc = [float(round_up_split(m)) / float(1 << (32 * m)) for m in range(30)]

    def p2_zero(D):
        return [[0.0] * (n + 1) for n in range(D + 1)]

    def p2_one(D):
        p = p2_zero(D)
        p[0][0] = 1.0
        return p

    def p2_add(A, B, D):
        return [[A[n][j] + B[n][j] for j in range(n + 1)] for n in range(D + 1)]

    def p2_push(A, a, b, D):
        out = p2_zero(D)
        for n in range(D):
            rn, dst = A[n], out[n + 1]
            for j, val in enumerate(rn):
                if val:
                    dst[j] += val * a
                    dst[j + 1] += val * b
        return out

    def p2_mul(A, B, D):
        out = p2_zero(D)
        nzb = [(nb, [(jb, vb) for jb, vb in enumerate(B[nb]) if vb]) for nb in range(D + 1) if any(B[nb])]
        for na in range(D + 1):
            ra = A[na]
            if not any(ra):
                continue
            for ja, va in enumerate(ra):
                if not va:
                    continue
                for nb, bitems in nzb:
                    if na + nb > D:
                        break
                    dst = out[na + nb]
                    for jb, vb in bitems:
                        dst[ja + jb] += va * vb
        return out

    def p2_sq64(P, D):
        mn = min((v for row in P for v in row if v > 0.0), default=0.0)
        if mn == 0.0:
            return P
        _, exp = math.frexp(mn)
        step = math.ldexp(1.0, exp - 64)
        return [[(math.ceil(v / step) * step) if v > 0.0 else 0.0 for v in row] for row in P]

    def p3_zero(D):
        return [[[0.0] * (e + 1) for _ in range(e + 1)] for e in range(D + 1)]

    def p3_one(D):
        p = p3_zero(D)
        p[0][0][0] = 1.0
        return p

    def p3_add(A, B, D):
        return [[[A[e][s][j] + B[e][s][j] for j in range(e + 1)] for s in range(e + 1)] for e in range(D + 1)]

    def p3_push(P, f0, f1, mult, D):
        out = p3_zero(D)
        if D == 0 or mult == 0.0:
            return out
        c0 = P[0][0][0]
        if c0:
            out[1][0][0] += c0 * f0[0] * mult
            out[1][0][1] += c0 * f0[1] * mult
            out[1][1][0] += c0 * f0[2] * mult
            out[1][1][1] += c0 * f0[3] * mult
        a1, b1, c1, d1 = f1[0] * mult, f1[1] * mult, f1[2] * mult, f1[3] * mult
        for e in range(1, D):
            pe, dst = P[e], out[e + 1]
            for s in range(e + 1):
                ps = pe[s]
                if not any(ps):
                    continue
                ds0, ds1 = dst[s], dst[s + 1]
                for j, val in enumerate(ps):
                    if val:
                        ds0[j] += val * a1
                        ds0[j + 1] += val * b1
                        ds1[j] += val * c1
                        ds1[j + 1] += val * d1
        return out

    def p3_mul(A, B, D, pos_b=False):
        out = p3_zero(D)
        b_lo = 1 if pos_b else 0
        nzb = []
        for eb in range(b_lo, D + 1):
            items = [(sb, jb, B[eb][sb][jb]) for sb in range(eb + 1) for jb in range(eb + 1) if B[eb][sb][jb]]
            if items:
                nzb.append((eb, items))
        for ea in range(D + 1):
            for sa in range(ea + 1):
                ra = A[ea][sa]
                if not any(ra):
                    continue
                for ja, va in enumerate(ra):
                    if not va:
                        continue
                    for eb, bitems in nzb:
                        if ea + eb > D:
                            break
                        dst = out[ea + eb]
                        for sb, jb, vb in bitems:
                            dst[sa + sb][ja + jb] += va * vb
        return out

    def p3_sq64(P, D):
        mn = min((v for mat in P for row in mat for v in row if v > 0.0), default=0.0)
        if mn == 0.0:
            return P
        _, exp = math.frexp(mn)
        step = math.ldexp(1.0, exp - 64)
        return [[[(math.ceil(v / step) * step) if v > 0.0 else 0.0 for v in row] for row in mat] for mat in P]

    def peak_sig_f(P, D, is_3d):
        lo, hi, pk, pk_val = D + 1, -1, 0, -1.0
        for e in range(D + 1):
            s_val = sum(sum(r) for r in P[e]) if is_3d else sum(P[e])
            if s_val > 0.0:
                if e < lo:
                    lo = e
                hi = e
                if s_val > pk_val:
                    pk_val = s_val
                    pk = e
        return (lo, hi, pk // 2)

    def solve_slot_f(is_3d: bool, slot: int, far: bool, pad: int, fresh: bool, roots: list, D: int):
        one = p3_one(D) if is_3d else p2_one(D)
        zero = p3_zero(D) if is_3d else p2_zero(D)
        if not any(kr > 0 for kr in roots) or D == 0:
            return {kr: one for kr in roots}
        raw_menu = guide.menu(slot, far, 2)
        levels = sorted(raw_menu)
        eff_fees = {}
        for v, (a, b, c, d) in raw_menu.items():
            if not is_3d:
                fo = (max(a, pad * b) / sc42, b / sc42)
                eff_fees[v] = (fo, fo)
            else:
                fo = (max(a, pad * b) / sc42, b / sc42, max(c, pad * d) / sc53, d / sc53)
                ff = (max(a, 12 * b) / sc42, b / sc42, max(c, 12 * d) / sc53, d / sc53) if fresh else fo
                eff_fees[v] = (ff, fo)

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

        def do_push_f(P, v, mult, D_lim, force_ord=False):
            f0, f1 = eff_fees[v]
            if force_ord:
                f0 = f1
            if not is_3d:
                return p2_push(P, f0[0] * mult, f0[1] * mult, D_lim)
            return p3_push(P, f0, f1, mult, D_lim)

        def is_nz_f(P, D_lim):
            return any(any(any(r) for r in P[e]) for e in range(D_lim + 1)) if is_3d else any(any(P[n]) for n in range(D_lim + 1))

        cur_fn = lambda _kq: one
        for idx_h, h in enumerate(levels):
            prev_fn = cur_fn
            if len(dom[h]) <= 1:
                cur_fn = lambda _kq: one
                continue
            is_top = (idx_h == len(levels) - 1)
            k_draws = sorted([k for k in dom[h] if k > 0 and guide.code(q, slot, h, k) == 1])
            k_splits = sorted([k for k in dom[h] if k > 0 and guide.code(q, slot, h, k) == 2])

            split_fn = None
            if k_splits:
                if blk_stride > 0 and h <= blk_max_h and not is_top:
                    buckets, bkt_of_k, cur_grp, cur_sig = [], {}, [], None
                    for k in k_splits:
                        c_k = (k + h - 1) // h
                        c_eff = min(c_k, D + 1)
                        m_top = min(c_k - 1, D)
                        s_top = (0, 0, 0) if k <= m_top * h else peak_sig_f(prev_fn(k - m_top * h), D, is_3d)
                        base_k = (c_eff - 1) * h if c_eff <= D else D * h
                        sig = (c_eff, s_top, (k - base_k - 1) // blk_stride)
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
                    bkt_polys = []
                    for grp in buckets:
                        m_lim = min((grp[0] + h - 1) // h, D)
                        res = zero
                        for m in range(m_lim + 1):
                            if grp[0] <= m * h:
                                env_m = one
                            else:
                                gs = [prev_fn(kk - m * h) for kk in grp]
                                if not is_3d:
                                    env_m = [[max(g[n][j] for g in gs) for j in range(n + 1)] for n in range(D + 1)]
                                else:
                                    env_m = [[[max(g[e][s][j] for g in gs) for j in range(e + 1)] for s in range(e + 1)] for e in range(D + 1)]
                            cur_m = env_m
                            for _ in range(m):
                                cur_m = do_push_f(cur_m, h, float(PRECISION), D)
                            sc_m = rf_sc[m]
                            if not is_3d:
                                res = [[res[n][j] + sc_m * cur_m[n][j] for j in range(n + 1)] for n in range(D + 1)]
                            else:
                                res = [[[res[e][s][j] + sc_m * cur_m[e][s][j] for j in range(e + 1)] for s in range(e + 1)] for e in range(D + 1)]
                        bkt_polys.append(res)
                    split_fn = lambda kk, bm=bkt_of_k, bp=bkt_polys: bp[bm[kk]]
                else:
                    sm = {}
                    def eval_sp_f(kk, hc=h, pf=prev_fn, memo=sm):
                        if kk not in memo:
                            m_lim = min((kk + hc - 1) // hc, D)
                            res = zero
                            for m in range(m_lim + 1):
                                cur_m = one if kk <= m * hc else pf(kk - m * hc)
                                for _ in range(m):
                                    cur_m = do_push_f(cur_m, hc, float(PRECISION), D)
                                sc_m = rf_sc[m]
                                if not is_3d:
                                    res = [[res[n][j] + sc_m * cur_m[n][j] for j in range(n + 1)] for n in range(D + 1)]
                                else:
                                    res = [[[res[e][s][j] + sc_m * cur_m[e][s][j] for j in range(e + 1)] for s in range(e + 1)] for e in range(D + 1)]
                            memo[kk] = res
                        return memo[kk]
                    split_fn = eval_sp_f

            def nd_fn(kk, hc=h, spf=split_fn):
                return one if (kk <= 0 or guide.code(q, slot, hc, kk) == 0) else spf(kk)

            if not k_draws:
                cur_fn = nd_fn
            else:
                runs = partition_draw_runs(k_draws, h)
                p_stage = nd_fn
                g_step = 4 if slot >= 10 else 2
                for run_ks in runs:
                    r_set = set(run_ks)
                    if not use_4band:
                        b_exit = {}
                        max_zb = -1
                        for k in run_ks:
                            for v in bands_map[h]:
                                kv = natsub(k, v)
                                if kv not in r_set:
                                    ph = do_push_f(p_stage(kv), v, float(round_up_draw(v, k)), D)
                                    if is_nz_f(ph, D):
                                        b_exit[k] = ph if k not in b_exit else (p3_add(b_exit[k], ph, D) if is_3d else p2_add(b_exit[k], ph, D))
                                        if k > max_zb:
                                            max_zb = k
                        if max_zb < 0:
                            p_stage = (lambda k_q, pf=p_stage, rs=r_set: zero if k_q in rs else pf(k_q))
                            continue
                        k_cut = min(run_ks[-1], max_zb + h * max(0, D - 1))
                        win, saved = {}, {}
                        q_set_h = queried_at[h]
                        for k in range(run_ks[0], k_cut + 1, g_step):
                            if k not in r_set:
                                continue
                            acc = b_exit.get(k, zero)
                            for v in bands_map[h]:
                                kv = k - v
                                if kv in win:
                                    ph = do_push_f(win[kv], v, float(round_up_draw(v, k)), D, force_ord=True)
                                    acc = p3_add(acc, ph, D) if is_3d else p2_add(acc, ph, D)
                            if is_nz_f(acc, D):
                                win[k] = acc
                                if k in q_set_h:
                                    saved[k] = acc
                            old_k = k - h
                            if old_k in win:
                                del win[old_k]
                        p_stage = (lambda k_q, pf=p_stage, rs=r_set, sv=saved: sv.get(k_q, zero) if k_q in rs else pf(k_q))
                    else:
                        b_exit = {}
                        for k in run_ks:
                            for v in bands_map[h]:
                                kv = natsub(k, v)
                                if kv not in r_set:
                                    ph = do_push_f(p_stage(kv), v, float(round_up_draw(v, k)), D)
                                    if is_nz_f(ph, D):
                                        b_exit[k] = ph if k not in b_exit else (p3_add(b_exit[k], ph, D) if is_3d else p2_add(b_exit[k], ph, D))
                        all_j = sorted(b_exit.keys())
                        if not all_j:
                            p_stage = (lambda k_q, pf=p_stage, rs=r_set: zero if k_q in rs else pf(k_q))
                            continue
                        sub_bands = []
                        for j in all_j:
                            if not sub_bands or j - sub_bands[-1][0] > g_step:
                                sub_bands.append([j])
                            else:
                                sub_bands[-1].append(j)
                        d_h = max(0, D - 1)
                        band_h = []
                        for js in sub_bands:
                            jb_min = js[0]
                            s_max = min(run_ks[-1] - jb_min, h * d_h)
                            hb = {0: (p3_one(d_h) if is_3d else p2_one(d_h))}
                            for s in range(g_step, s_max + 1, g_step):
                                acc_h = p3_zero(d_h) if is_3d else p2_zero(d_h)
                                denom = jb_min + s
                                for v in bands_map[h]:
                                    if v <= s and (s - v) in hb:
                                        ru_s = float(((v << 32) + denom - 1) // denom)
                                        ph = do_push_f(hb[s - v], v, ru_s, d_h, force_ord=True)
                                        acc_h = p3_add(acc_h, ph, d_h) if is_3d else p2_add(acc_h, ph, d_h)
                                if is_nz_f(acc_h, d_h):
                                    hb[s] = acc_h
                            band_h.append(([(j, b_exit[j]) for j in js], hb))
                        rc = {}
                        def make_4b_f(pf, rs, bh_l, dh_l, cache):
                            def fn(k_q):
                                if k_q not in rs:
                                    return pf(k_q)
                                if k_q not in cache:
                                    acc = zero
                                    for bp_s, hb in bh_l:
                                        for kj, bp in bp_s:
                                            if kj > k_q:
                                                break
                                            hk = hb.get(k_q - kj)
                                            if hk is not None:
                                                hk_pad = hk + (p3_zero(D)[dh_l + 1 :] if is_3d else p2_zero(D)[dh_l + 1 :])
                                                prod = p3_mul(bp, hk_pad, D) if is_3d else p2_mul(bp, hk_pad, D)
                                                acc = p3_add(acc, prod, D) if is_3d else p2_add(acc, prod, D)
                                    cache[k_q] = acc
                                return cache[k_q]
                            return fn
                        p_stage = make_4b_f(p_stage, r_set, band_h, d_h, rc)
                cur_fn = p_stage

        out = {}
        for kr in roots:
            res = cur_fn(kr)
            if use_sq64:
                res = p3_sq64(res, D) if is_3d else p2_sq64(res, D)
            out[kr] = res
        return out

    init_f, final_f = {}, {}
    max_nl = min(11, q)
    for big in active_bigs:
        D = q if big else min(12, q)
        pad_f = ref_rows.charge(q, big, 170)
        pad_b = ref_rows.charge(q, big, 104)
        early_s = {i: solve_slot_f(False, 4 + i, False, pad_f, False, [guide.invoice(q, 29 + i, q)], D)[guide.invoice(q, 29 + i, q)] for i in (1, 2, 3)}
        stack_f = {}
        for d, mm in ALL_DM:
            cur = p2_one(D)
            for i in range(3, d, -1):
                if (mm >> i) & 1:
                    cur = p2_mul(early_s[i], cur, D)
            stack_f[(d, mm)] = cur
        for d in range(4):
            step_h = (2 << d) - 2
            near_caps = [max(0, 512 - guide.window(q, 7 - d, 512) - 2 * q - k * step_h) for k in range(q + 1)]
            far_caps = [max(0, 256 - guide.window(q, 7 - d, 256) - 2 * q - k * step_h) for k in range(q + 1)]
            nm = solve_slot_f(False, d, False, pad_f, False, sorted(set(near_caps)), D)
            fm = solve_slot_f(False, d, True, pad_f, False, sorted(set(far_caps)), max(0, D - 1))
            anc_a = (max(1024, pad_f * 2) * PRECISION) / sc42
            anc_b = (2 * PRECISION) / sc42
            for k in range(q + 1):
                comb_p = nm[near_caps[k]]
                if D >= 1:
                    comb_p = p2_add(comb_p, p2_push(fm[far_caps[k]] + [[0.0] * (D + 1)], anc_a, anc_b, D), D)
                for mm in FIRST_MASKS[d]:
                    init_f[(d, mm, k, big)] = comb_p if mm == (1 << d) else p2_mul(comb_p, stack_f[(d, mm)], D)

        f_fr, f_or, iso_m = {}, {}, {}
        for i in range(4):
            cap_q = min(guide.invoice(q, 33 + i, n) for n in range(q + 1))
            ri = [cap_q]
            if i in (2, 3):
                ri = sorted(set(ri + [min(guide.invoice(q, 33 + i, n) for n in range(nl + 1)) for nl in range(max_nl + 1)]))
            m0 = solve_slot_f(True, 8 + i, False, pad_b, True, ri, D)
            f_fr[i] = m0[cap_q]
            if i in (2, 3):
                iso_m[i] = m0
            f_or[i] = solve_slot_f(True, 8 + i, False, pad_b, False, [cap_q], D)[cap_q] if (i < 3 and D >= 1) else p3_one(D)
        trie = {0: p3_one(D)}
        for i in (3, 2, 1, 0):
            bit = 1 << i
            cap_q = min(guide.invoice(q, 33 + i, n) for n in range(q + 1))
            for mhi, bcur in list(trie.items()):
                if cap_q <= 0:
                    trie[mhi | bit] = bcur
                elif mhi == 0:
                    trie[mhi | bit] = f_fr[i]
                else:
                    c0 = bcur[0][0][0]
                    part_pos = p3_mul(f_or[i], bcur, D, pos_b=True)
                    for e in range(D + 1):
                        for s in range(e + 1):
                            for j in range(e + 1):
                                part_pos[e][s][j] += c0 * f_fr[i][e][s][j]
                    trie[mhi | bit] = part_pos
        for v in range(16):
            if v in (4, 8):
                i0 = 2 if v == 4 else 3
                for nl in range(max_nl + 1):
                    cap_nl = min(guide.invoice(q, 33 + i0, n) for n in range(nl + 1))
                    final_f[(nl, v, big)] = iso_m[i0][cap_nl]
            else:
                final_f[(0, v, big)] = trie[v]

    return init_f, final_f


def verify_common_pair_table(q_lo: int = 3, q_hi: int = 28):
    """Self-contained reproduction of the Section 4 commonPairRowP intPrices table across q = q_lo..q_hi
       (both reachable-key zMax and ed99052cad unfiltered zMax, plus Regimes A, B, and C)."""
    t0 = time.time()
    cp_fn, uc_list = load_outer_constants_repo()
    F_b0, F_b1, F_b26, A7_f, D8_f = build_lane_tables_repo()
    t_table = sat.terminal_inputs()

    grid_price_f = [[0.0] * 30 for _ in range(7)]
    grid_price_f[6][0] = 1.0
    for c in range(6):
        for i in range(29 - c):
            tgrid = sat.up(t_table[c][i] << 74, moments.DEN * (256 ** i))
            grid_price_f[c][i] = float(tgrid * (256 ** i)) / float(1 << 74)

    comb_t = [[comb(n, k) for k in range(n + 1)] for n in range(30)]
    fact_f = [float(factorial(n)) for n in range(30)]
    desc_f = [[float(perm(n, r)) if r <= n else 0.0 for r in range(30)] for n in range(30)]
    A7_sum_f = [[[sum(A7_f[mm][k][n][j] for _, mm in ALL_DM) for j in range(k + n + 1)] for n in range(min(25, 28 - k) + 1)] for k in range(29)]
    D8_ne_f = [[[sum(D8_f[v][j][b][c] for v in range(1, 16)) for c in range(j + b + 1)] for b in range(min(25, 28 - j) + 1)] for j in range(29)]

    picks_cache = {}
    def get_picks(N, g, m, r):
        key = (N, g, m, r)
        if key not in picks_cache:
            y, z = min(N, g), min(min(N, g), m)
            tot = 0
            for x in range(z + 1):
                cx = comb_t[z][x] << (2 * x)
                for w in range(y - z + 1):
                    xw = x + w
                    if xw <= r and r - xw <= N - y:
                        tot += cx * (comb_t[y - z][w] << w) * comb_t[N - y][r - xw]
            picks_cache[key] = float(tot)
        return picks_cache[key]

    def compute_tg_vec(q, c, t_hot, k_med_tot, n_tot):
        if c >= 6:
            return [1.0] + [0.0] * q
        t_cnt = min(k_med_tot, t_hot)
        m_med = k_med_tot - t_cnt
        l_low = natsub(n_tot, k_med_tot)
        cur = grid_price_f[c][: q - c + 1]
        for cnt, w in ((t_cnt, 8.0 / 2048.0), (m_med, 4.0 / 2048.0), (l_low, 1.0 / 2048.0)):
            for _ in range(cnt):
                cur = [cur[idx] + w * (cur[idx + 1] if idx + 1 < len(cur) else 0.0) for idx in range(len(cur))]
        return [cur[y] if y < len(cur) else 0.0 for y in range(q + 1)]

    sums = Counter()
    sum_cap = 0.0
    nine_overs = []

    print("=" * 116)
    print(f"{'t':>2} {'q':>2} | {'pairCap':>11} | {'reach_intP':>11} | {'regA_reach':>11} | {'unfilt_intP':>11} | {'regA_unfilt':>11} | {'regB_unfilt':>11} | {'regC_unfilt':>11}")
    print("-" * 116)

    for q in range(q_lo, q_hi + 1):
        t_idx = q - 1
        cap_ug = PAIR_TICKS[t_idx] / 1e6
        sum_cap += cap_ug

        def fwd_step_f(cur_f, rn, rd, F_tbl):
            rnp, rdp = [float(rn ** i) for i in range(q + 1)], [float(rd ** i) for i in range(q + 1)]
            inv_rdq = 1.0 / float(rd ** q)
            s1a = {}
            for (lit, one, two, three, m1, m2, m3), ws in cur_f.items():
                sz = lit + one + two + three
                f_rem, um3, wb = q - sz, three - m3, ws * rdp[sz] * inv_rdq
                for t3 in range(min(25, m3) + 1):
                    k1 = (lit, one, two, f_rem, um3, m1, m2, t3)
                    s1a[k1] = s1a.get(k1, 0.0) + wb * float(comb_t[m3][t3] << (2 * t3))
            s1b = {}
            for (lit, one, two, f_rem, um3, m1, m2, t3), wt in s1a.items():
                for e3 in range(min(25 - t3, um3) + 1):
                    k2 = (lit, one, two, f_rem, m1, m2, t3 + e3)
                    s1b[k2] = s1b.get(k2, 0.0) + wt * float(comb_t[um3][e3] << e3)
            s1c = {}
            for (lit, one, two, f_rem, m1, m2, yv), wt in s1b.items():
                for ev in range(min(25 - yv, f_rem) + 1):
                    k3 = (lit, one, two, m1, m2, yv + ev)
                    s1c[k3] = s1c.get(k3, 0.0) + wt * float(comb_t[f_rem][ev]) * rnp[ev] * rdp[f_rem - ev]
            s2a = {}
            for (lit, one, two, m1, m2, ye), wt in s1c.items():
                um2 = two - m2
                for tm in range(min(25 - ye, m2) + 1):
                    k4 = (lit, one, um2, m1, m2 - tm, ye + tm, tm)
                    s2a[k4] = s2a.get(k4, 0.0) + wt * float(comb_t[m2][tm] << (2 * tm))
            s2b = {}
            for (lit, one, um2, m1, nm3, yetm, tm), wt in s2a.items():
                for e2 in range(min(25 - yetm, um2) + 1):
                    k5 = (lit, one, nm3 + (um2 - e2), m1, nm3, yetm + e2, tm + e2)
                    s2b[k5] = s2b.get(k5, 0.0) + wt * float(comb_t[um2][e2] << e2)
            nxt = {}
            for (lit, one, n3, m1, nm3, nv, tv), wtot in s2b.items():
                flnt = F_tbl[lit][nv][tv]
                k_tot = lit + nv
                for j in range(k_tot + 1):
                    z0, z1 = flnt[j]
                    no = k_tot - j
                    if z0:
                        nxt[(j, no, one, n3, 0, m1, nm3)] = nxt.get((j, no, one, n3, 0, m1, nm3), 0.0) + wtot * z0
                    if z1:
                        nxt[(j, no, one, n3, 1, m1, nm3)] = nxt.get((j, no, one, n3, 1, m1, nm3), 0.0) + wtot * z1
            return nxt

        dist_b3 = {}
        for k_idx, u, (rn, rd) in ((0, 16, (16, 15)), (1, 32, (32, 31)), (2, 64, (64, 63))):
            om = float(cp_fn(k_idx, t_idx) * uc_list[k_idx] * (10 ** 6))
            inv_uq = om / float(u ** q)
            st = {(i, 0, 0, 0, 0, 0, 0): float(comb_t[q][i] * ((u - 1) ** (q - i))) * inv_uq for i in range(1, q + 1)}
            st = fwd_step_f(st, 1, 1, F_b0)
            st = fwd_step_f(st, rn, rd, F_b1[k_idx])
            st = fwd_step_f(st, rn, rd, F_b26)
            for sk, vf in st.items():
                dist_b3[sk] = dist_b3.get(sk, 0.0) + vf

        cur_f = dist_b3
        for rn, rd in ((31, 30), (481, 480), (1, 1), (1, 1)):
            cur_f = fwd_step_f(cur_f, rn, rd, F_b26)

        col = {}
        for (lit, one, two, three, m1, m2, m3), ws in cur_f.items():
            ck = (lit, one, two + three, m1, m2 + m3)
            col[ck] = col.get(ck, 0.0) + ws
        w1 = {}
        for (kl, io, g23, m1, m23), ws in col.items():
            nr = q - kl - io
            for r in range(nr + 1):
                pr = get_picks(nr, g23, m23, r)
                if pr:
                    w1[(kl, io, m1, r)] = w1.get((kl, io, m1, r), 0.0) + ws * pr
        w2 = {}
        for (kl, io, m1, r), wt in w1.items():
            for a in range(io + 1):
                pa = get_picks(io, io, m1, a)
                if pa:
                    w2[(kl, r, a, io - a)] = w2.get((kl, r, a, io - a), 0.0) + wt * pa
        w3 = {}
        for (kl, r, a, lr), wt in w2.items():
            for n in range(min(25, r) + 1):
                w3[(kl, n, r - n + a, lr)] = w3.get((kl, n, r - n + a, lr), 0.0) + wt * float(comb_t[r][n])

        inv_2048_pow = [2048.0 ** (-p) for p in range(q + 1)]
        tg_cache = {}
        def get_tg(c, t_hot, k_med, n_tot):
            key = (6, 0, 0, 0) if c >= 6 else (c, t_hot, k_med, n_tot)
            if key not in tg_cache:
                tg_cache[key] = compute_tg_vec(q, c, t_hot, k_med, n_tot)
            return tg_cache[key]

        w_unit = [[[0.0] * (q + 1) for _ in range(q + 1)] for _ in range(q + 1)]
        w_plus = [[[[0.0] * (q + 1) for _ in range(k_tot + 1)] for _ in range(q + 1)] for k_tot in range(q + 1)]

        maj_unit_c, maj_plus_c, min_cells, maj_pre = {}, {}, [], {}
        for (kl, n, rna, lr), wt in w3.items():
            k_tot = kl + n
            if k_tot >= 5:
                as_kn = A7_sum_f[kl][n]
                for j in range(k_tot + 1):
                    if as_kn[j]:
                        maj_pre[(k_tot, j, rna, lr)] = maj_pre.get((k_tot, j, rna, lr), 0.0) + wt * as_kn[j]
            else:
                min_cells.append((kl, n, rna, lr, wt))

        maj_w = {}
        for (k_tot, j, rna, lr), wtj in maj_pre.items():
            for b in range(min(25, rna) + 1):
                p = rna - b
                if k_tot + b + p <= q:
                    maj_w[(k_tot, j, b, p, lr)] = maj_w.get((k_tot, j, b, p, lr), 0.0) + wtj * float(comb_t[rna][b]) * inv_2048_pow[p]

        fine_pre = {}
        for kl, n, rna, lr, wt in min_cells:
            k_tot = kl + n
            as_kn = A7_sum_f[kl][n]
            for j in range(k_tot + 1):
                for b in range(min(25, rna) + 1):
                    p = rna - b
                    if k_tot + b + p > q:
                        continue
                    wb = wt * float(comb_t[rna][b]) * inv_2048_pow[p]
                    h = j + b
                    if h >= 6:
                        if as_kn[j]:
                            maj_w[(k_tot, j, b, p, lr)] = maj_w.get((k_tot, j, b, p, lr), 0.0) + wb * as_kn[j]
                    else:
                        for c in range(h + 1):
                            fpk = (kl, n, j, b, c, p, natsub(k_tot + b + lr, c))
                            fine_pre[fpk] = fine_pre.get(fpk, 0.0) + wb

        fine_tg = {}
        for (kl, n, j, b, c, p, k_base), wb in fine_pre.items():
            k_tot, h, kj = kl + n, j + b, kl + n - j
            t_hot = h - c
            act_v = [(h if (v in (4, 8)) else 0, v, D8_f[v][j][b][c]) for v in range(16) if D8_f[v][j][b][c]]
            if not act_v:
                continue
            for s in range(kj + 1):
                if p + s > q - c:
                    continue
                w_s = wb * desc_f[kj][s]
                tg = get_tg(c, t_hot, natsub(k_base, s), natsub(q - c, p + s))
                for nl, v, dv in act_v:
                    kt = (kl, n, j, nl, v, p, s)
                    m_sdv = w_s * dv
                    dst = fine_tg.get(kt)
                    if dst is None:
                        fine_tg[kt] = [tg[y] * m_sdv for y in range(q + 1)]
                    else:
                        for y in range(q + 1):
                            dst[y] += tg[y] * m_sdv

        w_fine_short = {}
        w_fine_big = {}
        big_act = (q >= 13)
        for (kl, n, j, nl, v, p, s), tg_arr in fine_tg.items():
            k_tot = kl + n
            lk = last_key_rear(nl, v)
            for d, mm in ALL_DM:
                adm = A7_f[mm][kl][n][j]
                if not adm:
                    continue
                fk_s = (d, mm, nl, v, k_tot)
                tbl_s = w_fine_short.get(fk_s)
                if tbl_s is None:
                    tbl_s = [[[0.0] * (q + 1) for _ in range(k_tot + 1)] for _ in range(q + 1)]
                    w_fine_short[fk_s] = tbl_s
                dst_s = tbl_s[p][s]
                for y in range(q + 1):
                    dst_s[y] += tg_arr[y] * adm
                if big_act:
                    fk_b = (bin(mm).count("1"), lk, k_tot)
                    tbl_b = w_fine_big.get(fk_b)
                    if tbl_b is None:
                        tbl_b = [[[0.0] * (q + 1) for _ in range(k_tot + 1)] for _ in range(q + 1)]
                        w_fine_big[fk_b] = tbl_b
                    dst_b = tbl_b[p][s]
                    for y in range(q + 1):
                        dst_b[y] += tg_arr[y] * adm

        for (k_tot, j, b, p, lr), wmaj in maj_w.items():
            h, kj = j + b, k_tot - j
            d0_jb, dne_jb = D8_f[0][j][b], D8_ne_f[j][b]
            for c in range(h + 1):
                d0, dne = d0_jb[c], dne_jb[c]
                k_base, t_hot = natsub(k_tot + b + lr, c), h - c
                if d0 and p <= q - c:
                    ukey = (k_tot, p, 6, 0, 0) if c >= 6 else (k_tot, p, c, t_hot, k_base)
                    maj_unit_c[ukey] = maj_unit_c.get(ukey, 0.0) + wmaj * d0
                if dne:
                    pkey = (k_tot, kj, p, 6, 0, 0) if c >= 6 else (k_tot, kj, p, c, t_hot, k_base)
                    maj_plus_c[pkey] = maj_plus_c.get(pkey, 0.0) + wmaj * dne

        for (k_tot, p, cc, th, kb), m0 in maj_unit_c.items():
            tg0 = get_tg(cc, th, kb, natsub(q - cc, p))
            dst0 = w_unit[k_tot][p]
            for y in range(q + 1):
                if tg0[y]:
                    dst0[y] += m0 * tg0[y]

        for (k_tot, kj, p, cc, th, kb), md in maj_plus_c.items():
            for s in range(kj + 1):
                if cc < 6 and p + s > q - cc:
                    continue
                tg = get_tg(cc, th, natsub(kb, s), natsub(q - cc, p + s))
                dstp = w_plus[k_tot][p][s]
                mp = md * desc_f[kj][s]
                for y in range(q + 1):
                    if tg[y]:
                        dstp[y] += mp * tg[y]

        max_nl = min(11, q)
        allowed_nv_ne = [(nl, v) for v in range(1, 16) for nl in range((max_nl + 1) if v in (4, 8) else 1)]
        reach_set = {0, 1, 2, 3, 4, 5, 10, 11}
        reach_nv_ne = [(nl, v) for (nl, v) in allowed_nv_ne if (v not in (4, 8) or nl in reach_set)]
        allowed_nv_all = [(0, 0)] + allowed_nv_ne
        big_act = (q >= 13)
        active_bigs = (False, True) if big_act else (False,)

        def eval_fee_dot(ff_map, zr_map, p_max, s_max):
            out = [[[0.0] * (q + 1) for _ in range(s_max + 1)] for _ in range(p_max + 1)]
            regs = [(False, 0, min(12, q), 0, min(12, q))]
            if big_act:
                regs.append(("early", 13, q, 0, q))
                regs.append(("late", 0, 12, 13, q))
            for rtag, a_lo, a_hi, e_lo, e_hi in regs:
                bg = (rtag is not False)
                ff, zr = ff_map[bg], zr_map[bg]
                d_cur = q if bg else min(12, q)
                for r in range(d_cur + 1):
                    lterms = []
                    for a in range(max(r, a_lo), min(d_cur, a_hi) + 1):
                        fa = ff[a]
                        yl = [(e1 - r, fa[e1] * float(comb_t[e1][r])) for e1 in range(r, a + 1) if fa[e1]]
                        if yl:
                            lterms.append((a, yl))
                    if not lterms:
                        continue
                    for s in range(min(s_max, d_cur) + 1):
                        for e in range(max(s + r, e_lo), min(d_cur, e_hi) + 1):
                            eb = e - s - r
                            df = desc_f[e - s][r]
                            ze = zr[e][s]
                            yr = [(j2, ze[j2] * df) for j2 in range(e + 1) if ze[j2]]
                            if not yr:
                                continue
                            for a, yl in lterms:
                                p = a + eb
                                if p > p_max:
                                    continue
                                fp = fact_f[p]
                                dst = out[p][s]
                                for y1, v1 in yl:
                                    v1f = v1 * fp
                                    for y2, v2 in yr:
                                        if y1 + y2 <= q:
                                            dst[y1 + y2] += v1f * v2
            return out

        def eval_reg_dot(ff, zr, d_cur, a_lo, a_hi, e_lo, e_hi, p_max, s_max):
            out = [[[0.0] * (q + 1) for _ in range(s_max + 1)] for _ in range(p_max + 1)]
            for r in range(d_cur + 1):
                lterms = []
                for a in range(max(r, a_lo), min(d_cur, a_hi) + 1):
                    fa = ff[a]
                    yl = [(e1 - r, fa[e1] * float(comb_t[e1][r])) for e1 in range(r, a + 1) if fa[e1]]
                    if yl:
                        lterms.append((a, yl))
                if not lterms:
                    continue
                for s in range(min(s_max, d_cur) + 1):
                    for e in range(max(s + r, e_lo), min(d_cur, e_hi) + 1):
                        eb = e - s - r
                        df = desc_f[e - s][r]
                        ze = zr[e][s]
                        yr = [(j2, ze[j2] * df) for j2 in range(e + 1) if ze[j2]]
                        if not yr:
                            continue
                        for a, yl in lterms:
                            p = a + eb
                            if p > p_max:
                                continue
                            fp = fact_f[p]
                            dst = out[p][s]
                            for y1, v1 in yl:
                                v1f = v1 * fp
                                for y2, v2 in yr:
                                    if y1 + y2 <= q:
                                        dst[y1 + y2] += v1f * v2
            return out

        def score_menus_both(init_r, final_r):
            """Returns (reach_zMax_uG, unfilt_zMax_uG) sharing unit + fine contractions."""
            d_short = min(12, q)
            xmax = {
                k_tot: {
                    bg: [[max(init_r[(d, mm, k_tot, bg)][l][j] for d, mm in ALL_DM) for j in range(l + 1)] for l in range((q if bg else d_short) + 1)]
                    for bg in active_bigs
                }
                for k_tot in range(q + 1)
            }
            base_ug = 0.0
            for k_tot in range(q + 1):
                p_max = q - k_tot
                for p in range(p_max + 1):
                    wu = w_unit[k_tot][p]
                    if not any(wu):
                        continue
                    fp = fact_f[p]
                    row = xmax[k_tot][False][p] if p <= 12 else xmax[k_tot][True][p]
                    for y in range(p + 1):
                        base_ug += wu[y] * fp * row[y]

            if w_fine_short:
                sup_lk = {}
                if big_act:
                    for bg in active_bigs:
                        d_cur = q if bg else d_short
                        by_lk = {}
                        for nl, v in allowed_nv_all:
                            by_lk.setdefault(last_key_rear(nl, v), []).append(final_r[(nl, v, bg)])
                        sup_lk[bg] = {lk: [[[max(t[e][s][j] for t in ts) for j in range(e + 1)] for s in range(e + 1)] for e in range(d_cur + 1)] for lk, ts in by_lk.items()}

                zclass_s = {}
                for nl, v in allowed_nv_all:
                    raw = final_r[(nl, v, False)]
                    if big_act:
                        lks = sup_lk[False][last_key_rear(nl, v)]
                        zclass_s[(nl, v)] = [[lks[e][s] if s >= 4 else raw[e][s] for s in range(e + 1)] for e in range(d_short + 1)]
                    else:
                        zclass_s[(nl, v)] = raw

                p_lim_s = min(24, q)
                for (d, mm, nl, v, k_tot), w_tbl in w_fine_short.items():
                    ft = eval_reg_dot(init_r[(d, mm, k_tot, False)], zclass_s[(nl, v)], d_short, 0, d_short, 0, d_short, p_lim_s, k_tot)
                    for p in range(p_lim_s + 1):
                        for s in range(k_tot + 1):
                            wf = w_tbl[p][s]
                            if not any(wf):
                                continue
                            fts = ft[p][s]
                            for y in range(q + 1):
                                if wf[y] and fts[y]:
                                    base_ug += wf[y] * fts[y]

                if big_act and w_fine_big:
                    sup_c = {}
                    for k_tot in range(min(4, q) + 1):
                        by_c = {}
                        for d, mm in ALL_DM:
                            by_c.setdefault(bin(mm).count("1"), []).append(init_r[(d, mm, k_tot, True)])
                        sup_c[k_tot] = {c: [[max(t[l][j] for t in ts) for j in range(l + 1)] for l in range(q + 1)] for c, ts in by_c.items()}
                    p_lim_b = min(25, q)
                    for (c_pop, lk, k_tot), w_tbl in w_fine_big.items():
                        ff_b = sup_c[k_tot][c_pop]
                        zr_b = sup_lk[True][lk]
                        ft1 = eval_reg_dot(ff_b, zr_b, q, 13, q, 0, q, p_lim_b, k_tot)
                        ft2 = eval_reg_dot(ff_b, zr_b, q, 0, 12, 13, q, p_lim_b, k_tot)
                        for p in range(p_lim_b + 1):
                            for s in range(k_tot + 1):
                                wf = w_tbl[p][s]
                                if not any(wf):
                                    continue
                                f1s, f2s = ft1[p][s], ft2[p][s]
                                for y in range(q + 1):
                                    if wf[y]:
                                        base_ug += wf[y] * (f1s[y] + f2s[y])

            outs = []
            for z_keys in (reach_nv_ne, allowed_nv_ne):
                zmax = {
                    bg: [[[max(final_r[(nl, v, bg)][e][s][j] for nl, v in z_keys) for j in range(e + 1)] for s in range(e + 1)] for e in range((q if bg else d_short) + 1)]
                    for bg in active_bigs
                }
                plus_ug = 0.0
                for k_tot in range(q + 1):
                    p_max = q - k_tot
                    if not any(any(any(w_plus[k_tot][p][s]) for s in range(k_tot + 1)) for p in range(p_max + 1)):
                        continue
                    ft = eval_fee_dot(xmax[k_tot], zmax, p_max, k_tot)
                    for p in range(p_max + 1):
                        for s in range(k_tot + 1):
                            wp = w_plus[k_tot][p][s]
                            if not any(wp):
                                continue
                            fts = ft[p][s]
                            for y in range(q + 1):
                                if wp[y] and fts[y]:
                                    plus_ug += wp[y] * fts[y]
                outs.append(base_ug + plus_ug)
            return outs[0], outs[1]

        m_ex = eval_menus_scaled_float(q, "cut_exact")
        m_ra = eval_menus_scaled_float(q, "cut_sq64")
        m_rb = eval_menus_scaled_float(q, "exit_band_H")
        m_rc = eval_menus_scaled_float(q, "blk4_le30")

        v_reach_ex, v_unf_ex = score_menus_both(*m_ex)
        v_reach_ra, v_unf_ra = score_menus_both(*m_ra)
        _, v_unf_rb = score_menus_both(*m_rb)
        _, v_unf_rc = score_menus_both(*m_rc)

        assert v_reach_ex <= cap_ug, f"reachable intPrices > pairCap at q={q}: {v_reach_ex:.9f} > {cap_ug:.9f}"
        assert v_reach_ra <= cap_ug, f"reachable Regime A > pairCap at q={q}: {v_reach_ra:.9f} > {cap_ug:.9f}"
        assert abs(v_reach_ra - v_reach_ex) < 1e-12
        assert abs(v_unf_ra - v_unf_ex) < 1e-12

        if v_unf_ex > cap_ug:
            nine_overs.append((q, v_unf_ex - cap_ug))

        sums["reach_ex"] += v_reach_ex
        sums["reach_ra"] += v_reach_ra
        sums["unf_ex"] += v_unf_ex
        sums["unf_ra"] += v_unf_ra
        sums["unf_rb"] += v_unf_rb
        sums["unf_rc"] += v_unf_rc

        print(f"{t_idx:2d} {q:2d} | {cap_ug:11.6f} | {v_reach_ex:11.6f} | {v_reach_ra:11.6f} | {v_unf_ex:11.6f} | {v_unf_ra:11.6f} | {v_unf_rb:11.6f} | {v_unf_rc:11.6f}", flush=True)

    print("-" * 116)
    print(f"SUM   | {sum_cap:11.6f} | {sums['reach_ex']:11.6f} | {sums['reach_ra']:11.6f} | {sums['unf_ex']:11.6f} | {sums['unf_ra']:11.6f} | {sums['unf_rb']:11.6f} | {sums['unf_rc']:11.6f}")
    if q_lo == 3 and q_hi == 28:
        over_qs = [x[0] for x in nine_overs]
        over_sum = sum(x[1] for x in nine_overs)
        over_peak_q, over_peak = max(nine_overs, key=lambda x: x[1])
        net_diff = sums["unf_ex"] - sum_cap
        assert over_qs == [15, 16, 17, 18, 19, 20, 22, 25, 28], f"Unexpected exceeding loads: {over_qs}"
        assert abs(over_sum - 0.040812) < 2e-6, f"Nine-over sum mismatch: {over_sum:.6f}"
        assert over_peak_q == 18 and abs(over_peak - 0.017282) < 2e-6, f"Peak mismatch: q={over_peak_q}, {over_peak:.6f}"
        assert abs(net_diff - 0.039500) < 2e-6, f"Net diff mismatch: {net_diff:.6f}"
        assert abs(sums["reach_ex"] - 1016.570548) < 2e-6, f"Reachable sum mismatch: {sums['reach_ex']:.6f}"
        assert abs(sums["unf_ex"] - 1016.613217) < 2e-6, f"Unfiltered sum mismatch: {sums['unf_ex']:.6f}"
        print(f"Verified reachable-zMax intPrices = {sums['reach_ex']:.6f} uG <= {sum_cap:.6f} uG = pairCap (all 26 loads <= pairCap)!")
        print(f"Verified unfiltered-zMax intPrices = {sums['unf_ex']:.6f} uG: 9 exceeding loads {over_qs} sum to +{over_sum:.6f} uG (peak +{over_peak:.6f} uG at q={over_peak_q}), net +{net_diff:.6f} uG.")
    print(f"Section 4 commonPairRowP table check completed in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    args = sys.argv[1:]
    if args and args[0] == "--table":
        q_min = int(args[1]) if len(args) > 1 else 3
        q_max = int(args[2]) if len(args) > 2 else 28
        verify_common_pair_table(q_min, q_max)
    else:
        q_min = int(args[0]) if len(args) > 0 else 3
        q_max = int(args[1]) if len(args) > 1 else 28
        verify_range(q_min, q_max)
        verify_common_pair_table(q_min, q_max)
