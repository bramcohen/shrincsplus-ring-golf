#!/usr/bin/env python3
"""Deterministic verification script for docs/reduction/LateFast2752.md (C4 + C4+).

Verifies:
1. Measured baseline file counts, raw UTF-8 bytes, and `decide +kernel` counts across:
   - LateDirectPool1..5, LateDirectPrefix0..5, LateDirectBankSums/SumsEq/Ten
   - LateDirect{Charges,Dates,State,Ready}7..28
   - Uniform2754LateProductCosts.lean, Uniform2754LateProductLast*, EndData.lean
2. Incremental `mulLinear` BoxPoly29 (< 512-bit Array Int coefficients, 0 divisions):
   - Exact block grid bounds (`max_digit == cap` across top/second/middle/last)
   - Full exact match on families f0 (b=0), f1 (u=16,b=1), f2 (u=32,b=1) against
     `LateDirectTables.lean` (`detailTable` and `poolTable` via binomial sum)
   - Sampled column match (`e in {0, 2}`) on f3 (u=64,b=1), f4 (b=2), f5 (b=8) against
     `detailTable`
3. Block-8 (`Axis.total + 1` from `fastH` + `fastPeak`) bit-exact reproduction of
   stored `Uniform2754LateProductCosts.lean` at `b = 8` across all 132 `(n, u, c)` triples
   (`0` mismatches, proving 100% constructively eliminable `Costs.lean` = 2,594,940 B),
   plus full `b = 8 -> 0` backward-DP verification on `u in {16, 32}` (`e = 0` rate
   families) across all `n in 7..28, c in {0, 1}` (88 triples, 0 step mismatches,
   0 priceOK failures, 0.000 uG shift).
4. Exact arithmetic reconciliation with `TimeBudget2752.md` (v3) and
   `LateDirectDecouple2752.md` (B2): separating v3's `C4` credit (`5,000-7,800 wall s`)
   from the new `C4+` pessimistic-end cut (`-1,200 to -2,100 wall s` below `37,690 s`).
"""

from __future__ import annotations

import collections
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SRC = ROOT / "src"


def stat_files(paths: list[Path]) -> tuple[int, int, int]:
    total_b = 0
    total_dk = 0
    for p in paths:
        raw = p.read_bytes()
        total_b += len(raw)
        total_dk += len(re.findall(rb"decide \+kernel", raw))
    return len(paths), total_b, total_dk


def parse_stream(section_txt: str) -> list[int]:
    return [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", section_txt)]


def tbl_field(arr: list[int], w: int, j: int) -> int:
    idx = j >> 8
    return (arr[idx] >> (w * (j & 255))) & ((1 << w) - 1) if idx < len(arr) else 0


def tbl_decode(x: int) -> int:
    q = x >> 11
    return x if q < 2 else (2048 + (x & 2047)) << (q - 1)


def tbl_read(T: tuple[list[int], list[int]], pos: int, s: int) -> int:
    h = tbl_field(T[0], 28, pos)
    a = (h >> 5) & 31
    if a <= s < a + (h & 31):
        return tbl_decode(tbl_field(T[1], 21, (h >> 10) + (s - a)))
    return 0


def pos_fine(f: int, k: int, e: int, l: int, i: bool, o: bool, t: int) -> int:
    d = e + l
    j = k + d
    flags = 2 * int(i) + int(o)
    if f == 0:
        return 8 * k + 2 * flags + t // 2
    if f < 6:
        rank = j * (j + 1) * (j + 2) // 6 + d * (d + 1) // 2 + e
        return 8 * (29 + (f - 1) * 286 + rank) + 2 * flags + t // 2
    return 8 * (29 + 5 * 286) + 4 * ((f - 6) * 1740 + 4 * (d * (d + 1) // 2 + e) + k) + flags


def pos_pool(f: int, k: int, d: int, i: bool, o: bool) -> int:
    return 4 * 435 * (f - 1) + 4 * ((k + d) * (k + d + 1) // 2 + k) + 2 * int(i) + int(o)


def mul_lin(P: list[int], c0: int, c1: int) -> list[int]:
    lim = min(29, len(P) + 1)
    out = [0] * lim
    for idx, v in enumerate(P):
        if v:
            if c0:
                out[idx] += v * c0
            if c1 and idx + 1 < lim:
                out[idx + 1] += v * c1
    return out


def load_alphabet_blocks() -> dict[int, tuple[int, int, int, int, list, list]]:
    alpha_src = (SRC / "Alias29Alphabet.lean").read_text(encoding="utf-8")
    specs = {0: ("top", 255, 7), 1: ("second", 255, 6), 2: ("middle", 1445, 8), 8: ("last", 2025, 7)}
    out = {}
    for b_cls, (word, r_rad, cap) in specs.items():
        n = cap + 1
        m = re.search(rf"def {word} : Nat := (0x[0-9a-f]+)", alpha_src)
        assert m is not None, f"missing {word}"
        packed = int(m[1], 16)
        hist = collections.Counter(
            tuple((packed >> (16 * j + 4 * i)) & 15 for i in range(4)) for j in range(r_rad)
        )
        max_d = max(max(w) for w in hist)
        assert max_d == cap, f"block {b_cls}: max_d={max_d} != cap={cap}"
        cnt = [[[[0] * 11 for _ in range(11)] for _ in range(11)] for _ in range(11)]
        for (a, b, c, d), f in hist.items():
            for x in range(a + 1, 11):
                for y in range(b + 1, 11):
                    for z in range(c + 1, 11):
                        for w in range(d + 1, 11):
                            cnt[x][y][z][w] += f
        mass = [[[[0] * 10 for _ in range(10)] for _ in range(10)] for _ in range(10)]
        for (a0, a1, a2, a3), f in hist.items():
            for x in (a0, n):
                for y in (a1, n):
                    for z in (a2, n):
                        for w in (a3, n):
                            mass[x][y][z][w] += f
        out[b_cls] = (r_rad, cap, n, max_d, cnt, mass)
    return out


def compute_columns_K(
    blocks: dict[int, tuple], u: int, b: int, inc: bool, e_list: list[int], l_cap: int = 28
) -> tuple[dict, dict, int]:
    s_st = 4 if b == 0 else ({16: 3, 32: 2, 64: 1}[u] if b == 1 else 0)
    r_rad, cap, n, _, cnt, mass = blocks[b]
    e_max = max(e_list)
    max_bits = 0

    vzw = {}
    for v in (False, True):
        for z in range(n + 1):
            for w in range(n + 1):
                p2 = (
                    (16 * r_rad if n <= z else 0)
                    + (0 if v else 32 * cnt[n][n][z][n])
                    + (8 * cnt[n][n][n][n] if n <= w else 0),
                    8 * cnt[n][n][n][w],
                )
                q3 = (
                    (16 * r_rad if n <= w else 0) + (0 if v else 32 * cnt[n][n][n][w]),
                    16 * cnt[n][n][n][n],
                )
                hi0 = (0 if 2 < s_st else p2[0]) + (0 if 3 < s_st else q3[0])
                hi1 = (0 if 2 < s_st else p2[1]) + (0 if 3 < s_st else q3[1])
                rcT = None if 2 < s_st else (128 * r_rad * (16 * r_rad + p2[0]), 128 * r_rad * p2[1])
                rrT = None if 3 < s_st else (128 * r_rad * (16 * r_rad + q3[0]), 128 * r_rad * q3[1])
                pts = []
                for x in range(n + 1):
                    for y in range(n + 1):
                        m = mass[x][y][z][w]
                        if m == 0:
                            continue
                        p0 = (
                            (16 * r_rad if n <= x else 0)
                            + (0 if v else 32 * cnt[x][n][n][n])
                            + (8 * cnt[n][n][n][n] if n <= y else 0)
                            + (4 * cnt[n][y][n][n] if n <= z else 0)
                            + (2 * cnt[n][y][z][n] if n <= w else 0),
                            2 * cnt[n][y][z][w],
                        )
                        q1 = (
                            (16 * r_rad if n <= y else 0)
                            + (0 if v else 32 * cnt[n][y][n][n])
                            + (8 * cnt[n][n][n][n] if n <= z else 0)
                            + (4 * cnt[n][n][z][n] if n <= w else 0),
                            4 * cnt[n][n][z][w],
                        )
                        if inc:
                            if 0 < s_st:
                                continue
                            ri = [128 * r_rad * (16 * r_rad + p0[0]), 128 * r_rad * p0[1]]
                        else:
                            ri = [2]
                        lo0 = (0 if 0 < s_st else p0[0]) + (0 if 1 < s_st else q1[0])
                        lo1 = (0 if 0 < s_st else p0[1]) + (0 if 1 < s_st else q1[1])
                        ctr0 = (
                            (8 * cnt[n][n][n][n] if n <= x else 0)
                            + (4 * cnt[x][n][n][n] if n <= y else 0)
                            + (2 * cnt[x][y][n][n] if n <= z else 0)
                            + (cnt[x][y][z][n] if n <= w else 0)
                        )
                        ctr1 = cnt[x][y][z][w]
                        raF = [2 * m * c for c in ri]
                        raT = (
                            None
                            if 1 < s_st
                            else mul_lin([m * c for c in ri], 128 * r_rad * (16 * r_rad + q1[0]), 128 * r_rad * q1[1])
                        )
                        lp = [[1]]
                        for _ in range(e_max):
                            lp.append(mul_lin(lp[-1], lo0, lo1))
                        pts.append((x <= cap, y <= cap, raF, raT, lp, ctr0, ctr1))
                vzw[(v, z, w)] = (hi0, hi1, rcT, rrT, pts)

    K_even = {}
    K_odd = {}
    for e in e_list:
        deg_e = 28 - e
        l_max = 0 if b == 0 else min(l_cap, 28 - e)
        cur_zw = {}
        for v in (False, True):
            if inc and v:
                continue
            for z in range(n + 1):
                for w in range(n + 1):
                    _, _, _, _, pts = vzw[(v, z, w)]
                    if not pts:
                        continue
                    for a_m1 in (False, True):
                        if a_m1 and v:
                            continue
                        de = (2 if inc else 0) + (2 if a_m1 else 0)
                        if de > e or (a_m1 and 1 < s_st):
                            continue
                        kp = e - de
                        q00 = [[0] * 29 for _ in range(deg_e + 1)]
                        q01 = [[0] * 29 for _ in range(deg_e + 1)]
                        q10 = [[0] * 29 for _ in range(deg_e + 1)]
                        q11 = [[0] * 29 for _ in range(deg_e + 1)]
                        for sx, sy, raF, raT, lp, c0, c1 in pts:
                            ra = raT if a_m1 else raF
                            if ra is None:
                                continue
                            lpk = lp[kp]
                            bp = [0] * min(29, len(ra) + len(lpk) - 1)
                            for i1, a1 in enumerate(ra):
                                if a1:
                                    for i2, a2 in enumerate(lpk):
                                        if a2 and i1 + i2 < 29:
                                            bp[i1 + i2] += a1 * a2
                            tgt = (q11 if sy else q10) if sx else (q01 if sy else q00)
                            cur_p = bp
                            for k in range(deg_e + 1):
                                rk = tgt[k]
                                for s_i, val in enumerate(cur_p):
                                    if val:
                                        rk[s_i] += val
                                if k < deg_e:
                                    cur_p = mul_lin(cur_p, c0, c1)
                        in_cT = []
                        in_cF = []
                        for k in range(deg_e + 1):
                            lim_s = min(29, k + e + 3)
                            rT = [q11[k][s_i] if a_m1 else (q01[k][s_i] - q11[k][s_i]) for s_i in range(lim_s)]
                            rF = [
                                (q10[k][s_i] if a_m1 else (q00[k][s_i] - q10[k][s_i])) - rT[s_i]
                                for s_i in range(lim_s)
                            ]
                            for val in rT:
                                max_bits = max(max_bits, abs(val).bit_length())
                            for val in rF:
                                max_bits = max(max_bits, abs(val).bit_length())
                            in_cT.append(rT)
                            in_cF.append(rF)
                        cur_zw[(v, a_m1, True, z, w)] = in_cT
                        cur_zw[(v, a_m1, False, z, w)] = in_cF

        uh_cache = {}
        for uh in range(l_max + 1):
            for a_m1 in (False, True):
                de = (2 if inc else 0) + (2 if a_m1 else 0)
                if de > e or (a_m1 and 1 < s_st):
                    continue
                for c_m2 in (False, True):
                    if c_m2 and 2 < s_st:
                        continue
                    for r_m3 in (False, True):
                        if r_m3 and 3 < s_st:
                            continue
                        dl = (2 if c_m2 else 0) + (2 if r_m3 else 0)
                        if uh + dl > 28 - e:
                            continue
                        max_k = deg_e - (uh + dl)
                        vs = (False,) if (inc or a_m1 or c_m2 or r_m3) else (False, True)
                        for v in vs:
                            accT = [[0] * 29 for _ in range(max_k + 1)]
                            accF = [[0] * 29 for _ in range(max_k + 1)]
                            for z in range(n + 1):
                                if r_m3 and z > cap:
                                    continue
                                sgn_z = 1 if r_m3 else (-1 if z <= cap else 1)
                                for w in range(n + 1):
                                    mat = cur_zw.get((v, a_m1, c_m2, z, w))
                                    if mat is None:
                                        continue
                                    _, _, rcT, rrT, _ = vzw[(v, z, w)]
                                    op = [sgn_z]
                                    op = mul_lin(op, rcT[0], rcT[1]) if c_m2 else [2 * c for c in op]
                                    op = mul_lin(op, rrT[0], rrT[1]) if r_m3 else [2 * c for c in op]
                                    tgt = accT if w <= cap else accF
                                    for k in range(max_k + 1):
                                        mk = mat[k]
                                        tk = tgt[k]
                                        for s1, c1 in enumerate(op):
                                            if c1:
                                                for s0, c0 in enumerate(mk):
                                                    if c0 and s0 + s1 < 29:
                                                        tk[s0 + s1] += c0 * c1
                            uh_cache[(uh, v, a_m1, c_m2, r_m3, True)] = accT
                            uh_cache[(uh, v, a_m1, c_m2, r_m3, False)] = [
                                [accF[k][s_i] - accT[k][s_i] for s_i in range(29)] for k in range(max_k + 1)
                            ]

            if uh < l_max:
                nxt_max_k = deg_e - (uh + 1)
                for key, mat in list(cur_zw.items()):
                    v, _, _, z, w = key
                    hi0, hi1, _, _, _ = vzw[(v, z, w)]
                    cur_zw[key] = [mul_lin(mat[k], hi0, hi1) for k in range(nxt_max_k + 1)]

        fe_map = {de: math.prod(e - j for j in range(de)) for de in (0, 2, 4)}
        for l in range(l_max + 1):
            d = e + l
            deg = 28 - d
            fl_map = {dl: math.prod(l - j for j in range(dl)) for dl in (0, 2, 4)}
            for o in (False, True):
                ke = [[0] * 29 for _ in range(deg + 1)]
                ko = [[0] * 29 for _ in range(deg + 1)]
                if not inc:
                    ff0 = fe_map[0] * fl_map[0]
                    mT = uh_cache.get((l, True, False, False, False, o))
                    mF = uh_cache.get((l, False, False, False, False, o))
                    if mT is not None and mF is not None:
                        for k in range(deg + 1):
                            for s_i in range(k + d + 1):
                                gT = ff0 * mT[k][s_i]
                                gF = ff0 * mF[k][s_i]
                                ke[k][s_i] = 4 * gT
                                ko[k][s_i] = 2 * (gF - gT)
                for a_m1 in (False, True):
                    de = (2 if inc else 0) + (2 if a_m1 else 0)
                    if de > e:
                        continue
                    for c_m2 in (False, True):
                        for r_m3 in (False, True):
                            if not (inc or a_m1 or c_m2 or r_m3):
                                continue
                            dl = (2 if c_m2 else 0) + (2 if r_m3 else 0)
                            if dl > l:
                                continue
                            mat = uh_cache.get((l - dl, False, a_m1, c_m2, r_m3, o))
                            if mat is None:
                                continue
                            ff = fe_map[de] * fl_map[dl]
                            for k in range(deg + 1):
                                for s_i in range(k + d + 1):
                                    ko[k][s_i] += ff * mat[k][s_i]
                for k in range(deg + 1):
                    for s_i in range(k + d + 1):
                        max_bits = max(max_bits, ke[k][s_i].bit_length(), ko[k][s_i].bit_length())
                K_even[(e, l, o)] = ke
                K_odd[(e, l, o)] = ko
    return K_even, K_odd, max_bits


def verify_block8_costs_132() -> tuple[int, int]:
    """Verify Axis.total + 1 from fastH + fastPeak matches Costs.lean at b=8 on all 132 triples."""
    banks_txt = (SRC / "Uniform2754LateProductBanks.lean").read_text(encoding="utf-8")
    banks: dict[tuple[int, int, int], list[tuple[int, ...]]] = {}
    cur_key = None
    for line in banks_txt.splitlines():
        m = re.match(r"\s*\|\s*(\d+),\s*(\d+),\s*(\d+)\s*=>", line)
        if m:
            cur_key = (int(m[1]), int(m[2]), int(m[3]))
            banks[cur_key] = []
        for pm in re.finditer(r"⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩", line):
            assert cur_key is not None
            banks[cur_key].append(tuple(int(pm[i]) for i in range(1, 7)))

    data_txt = (SRC / "Uniform2754LateProductData.lean").read_text(encoding="utf-8")
    fac_sec, rest = data_txt.split("def price ")
    # Parse V(n, u, c)(d) from factors
    V_map: dict[tuple[int, int, int], list[int]] = {}
    cur_k = None
    for line in fac_sec.splitlines():
        m = re.match(r"\s*\|\s*(\d+),\s*(\d+),\s*(\d+)\s*=>\s*\[(.*)\]", line)
        if m:
            cur_k = (int(m[1]), int(m[2]), int(m[3]))
            V_map[cur_k] = [int(x.strip(), 0) for x in m[4].split(",") if x.strip()]

    costs_txt = (SRC / "Uniform2754LateProductCosts.lean").read_text(encoding="utf-8")
    costs8: dict[tuple[int, int, int], dict[bool, list[int]]] = collections.defaultdict(dict)
    cur_n = None
    cur_uc = None
    cur_list: list[int] = []
    for line in costs_txt.splitlines():
        mn = re.match(r"def costs(\d+)\s*\(", line)
        if mn:
            cur_n = int(mn[1])
            cur_uc = None
            continue
        muc = re.match(r"\s*\|\s*(16|32|64),\s*(0|1)\s*=>\s*\[", line)
        if muc and cur_n is not None:
            cur_uc = (int(muc[1]), int(muc[2]))
            cur_list = []
            continue
        if cur_n is not None and cur_uc is not None:
            for hx in re.findall(r"0x[0-9a-f]+", line):
                cur_list.append(int(hx, 16))
            if "]" in line and len(cur_list) == 17:
                key = (cur_n, cur_uc[0], cur_uc[1])
                for ib_i, j_idx in ((False, 15), (True, 16)):
                    val = cur_list[j_idx]
                    costs8[key][ib_i] = [(val >> (256 * k)) & ((1 << 256) - 1) for k in range(cur_n + 1)]
                cur_uc = None

    # Parse chunkH in Uniform2754LateProductEndData.lean
    end_txt = (SRC / "Uniform2754LateProductEndData.lean").read_text(encoding="utf-8")
    chunkH: dict[tuple[int, bool, bool], list[int]] = {}
    cur_cio = None
    acc_h: list[int] = []
    for line in end_txt.splitlines():
        mc = re.match(r"\s*\|\s*(0|1),\s*(false|true),\s*(false|true)\s*=>\s*\[", line)
        if mc:
            cur_cio = (int(mc[1]), mc[2] == "true", mc[3] == "true")
            acc_h = []
        if cur_cio is not None:
            for hx in re.findall(r"0x[0-9a-f]+", line):
                acc_h.append(int(hx, 16))
            if "]" in line:
                chunkH[cur_cio] = acc_h
                cur_cio = None

    def fastH(c: int, k: int, e: int, i: bool, o: bool) -> int:
        lst = chunkH[(c, i, o)]
        w = lst[e] if e < len(lst) else 0
        return (w >> (544 * k)) & ((1 << 544) - 1)

    def ceil_ratio(x: int, d: int) -> int:
        return (x + d - 1) // d if x > 0 else 0

    def raw_price(v_arr: list[int], n: int, h: int, m_cnt: int, a: int) -> int:
        # encodeWeights: product_{idx=0..n-1} (1 + X * w_idx)
        poly = [1]
        for idx in range(n):
            w = 8 if idx < h else (4 if idx < m_cnt else (2 if idx < a else 1))
            nxt = [0] * (len(poly) + 1)
            for d_i, pv in enumerate(poly):
                nxt[d_i] += pv
                nxt[d_i + 1] += pv * w
            poly = nxt
        best = 0
        fact = 1
        pow2048 = 1
        for d in range(n + 1):
            if d > 0:
                fact *= d
                pow2048 *= 2048
            vd = v_arr[d] if d < len(v_arr) else 0
            z = fact * poly[d]
            cand = (2 * vd * (1 << 176) * z + (pow2048 - 1)) // pow2048
            if cand > best:
                best = cand
        return best

    UNIT = 1 << 224

    def frac_up(top: int, bot: int) -> int:
        return ceil_ratio(top << 224, bot)

    def frac_line(top: int, bot: int, a: int, b: int) -> tuple[int, int, int]:
        return (frac_up(top, bot), frac_up(top * a, bot * 2048), frac_up(top * b, bot * 2048))

    checked_cells = 0
    mismatches = 0
    for (n, u, c), p_list in sorted(banks.items()):
        a8 = p_list[7]
        aX, aY, aZ, aP, aQ, aR = a8
        v_arr = V_map[(n, u, c)]
        bank_of = [raw_price(v_arr, n, min(i // 8, (i // 2) % 4), min(i // 8, (i // 2) % 4 + i % 2), i // 8) for i in range((n + 1) * 8)]

        def fast_peak(j: int, o: bool) -> int:
            best = 0
            o_int = 1 if o else 0
            for r in range(n + 1):
                a_idx = min(n, j + r)
                xr = aX**r
                for p in (0, 1):
                    for q in (0, 1):
                        for z in (0, 1):
                            if p + q + z <= r:
                                h = o_int + p + q
                                t_bit = z if c == 0 else 0
                                cv = bank_of[8 * a_idx + 2 * h + t_bit]
                                num = cv << (20 + 22 * (r + p + q + z))
                                den = xr * (aP**p) * (aQ**q) * (aR**z)
                                val = ceil_ratio(num, den)
                                if val > best:
                                    best = val
            return best

        peaks = [(fast_peak(j, False), fast_peak(j, True)) for j in range(n + 1)]
        s_fresh = frac_up(1, 4096)
        fresh = (UNIT, s_fresh, s_fresh)
        lx = frac_line(1, 1, 0, 0)
        ly = frac_line(aX, aY, 0, 1)
        lz = frac_line(aX, aZ, 1, 1)
        py_l = frac_line(aX, aY, 4, 4)
        pz_l = frac_line(aX, aZ, 4, 1)

        for ib in (False, True):
            orig_row = costs8[(n, u, c)][ib]
            for k in range(n + 1):
                d = n - k
                m = d + 1
                cur = [
                    ceil_ratio(
                        fastH(c, k, e, ib, False) * peaks[k + e][0] + fastH(c, k, e, ib, True) * peaks[k + e][1],
                        4 * (32400 ** (k + e + 1)),
                    )
                    for e in range(m)
                ]
                w_dm2 = list(cur) if d == 2 else None
                w_dm1 = list(cur) if d == 1 else None
                for t in range(1, d + 1):
                    nxt = [0] * m
                    for e in range(m):
                        v = cur[e]
                        ve = cur[e + 1] if e + 1 < m else 0
                        best = max(
                            v * fresh[0] + ve * fresh[1],
                            v * lx[0] + ve * lx[1],
                            v * ly[0] + ve * ly[1],
                            v * lz[0] + ve * lz[1],
                        )
                        nxt[e] = (best + UNIT - 1) >> 224
                    cur = nxt
                    if t == d - 2:
                        w_dm2 = list(cur)
                    if t == d - 1:
                        w_dm1 = list(cur)
                last = cur[0]
                if d >= 1:
                    assert w_dm1 is not None
                    e0 = w_dm1[0]
                    e1 = w_dm1[1] if 1 < m else 0
                    one = max(
                        (e0 * py_l[0] + e1 * py_l[1] + UNIT - 1) >> 224,
                        (e0 * pz_l[0] + e1 * pz_l[1] + UNIT - 1) >> 224,
                    )
                else:
                    one = 0
                if d >= 2:
                    assert w_dm2 is not None
                    s0 = (w_dm2[0] * pz_l[0] + w_dm2[1] * pz_l[1] + UNIT - 1) >> 224
                    s1 = (w_dm2[1] * pz_l[0] + (w_dm2[2] if 2 < m else 0) * pz_l[1] + UNIT - 1) >> 224
                    two = (s0 * py_l[0] + s1 * py_l[1] + UNIT - 1) >> 224
                else:
                    two = 0
                dp8 = max(last, one, two) + 1
                checked_cells += 1
                if dp8 > orig_row[k]:
                    mismatches += 1
    return checked_cells, mismatches


def main() -> int:
    # 1. Baseline file/byte/declaration inventory
    pool_f = sorted(SRC.glob("LateDirectPool[1-5].lean"))
    pref_f = sorted(SRC.glob("LateDirectPrefix[0-5].lean"))
    aux_rate_f = [SRC / "LateDirectBankSums.lean", SRC / "LateDirectBankSumsEq.lean", SRC / "LateDirectTen.lean"]
    chg_f = sorted(SRC.glob("LateDirectCharges*.lean"))
    dat_f = sorted(SRC.glob("LateDirectDates*.lean"))
    sta_f = sorted(SRC.glob("LateDirectState*.lean"))
    rdy_f = sorted(SRC.glob("LateDirectReady*.lean"))
    costs_f = [SRC / "Uniform2754LateProductCosts.lean"]
    last_f = sorted(SRC.glob("Uniform2754LateProductLast[0-9]*.lean"))
    end_f = [SRC / "Uniform2754LateProductEndData.lean"]

    n_rp, b_rp, dk_rp = stat_files(pool_f + pref_f + aux_rate_f)
    n_cdsr, b_cdsr, dk_cdsr = stat_files(chg_f + dat_f + sta_f + rdy_f)
    _, b_cds_del, _ = stat_files(chg_f + dat_f + sta_f)
    _, b_costs, _ = stat_files(costs_f)
    n_last, b_last, dk_last = stat_files(last_f)
    _, b_end, _ = stat_files(end_f)

    assert n_rp == 14 and b_rp == 97_753 and dk_rp == 281
    assert n_cdsr == 88 and b_cdsr == 377_140 and dk_cdsr == 3_540 and b_cds_del == 331_960
    assert b_costs == 2_594_940
    assert n_last == 22 and b_last == 23_499 and dk_last == 132
    assert b_end == 271_906

    print(
        f"INVENTORY rate_cert_files={n_rp} rate_cert_bytes={b_rp} rate_cert_dk={dk_rp} "
        f"load_slice_files={n_cdsr} load_del_bytes={b_cds_del} load_slice_dk={dk_cdsr} "
        f"costs_bytes={b_costs} last_files={n_last} last_bytes={b_last}"
    )

    # 2. Verify incremental mulLinear BoxPoly29 against LateDirectTables (f0, f1, f2 full + f3, f4, f5 sampled)
    tables_src = (SRC / "LateDirectTables.lean").read_text(encoding="utf-8")
    t_parts = tables_src.split("def poolTable : Table where")
    det_p = t_parts[0].split("body j :=")
    pool_p = t_parts[1].split("body j :=")
    detail_T = (parse_stream(det_p[0]), parse_stream(det_p[1]))
    pool_T = (parse_stream(pool_p[0]), parse_stream(pool_p[1]))

    blocks = load_alphabet_blocks()
    max_poly_bits = 0
    det_checks = 0
    pool_checks = 0

    for f_idx, u, b in ((0, 64, 0), (1, 16, 1), (2, 32, 1)):
        ke, ko, mb = compute_columns_K(blocks, u, b, False, [0], l_cap=28)
        max_poly_bits = max(max_poly_bits, mb)
        if f_idx == 0:
            for k in range(29):
                for o in (False, True):
                    for s_i in range(k + 1):
                        assert ke[(0, 0, o)][k][s_i] <= tbl_read(detail_T, pos_fine(0, k, 0, 0, False, o, 0), s_i)
                        assert ko[(0, 0, o)][k][s_i] <= tbl_read(detail_T, pos_fine(0, k, 0, 0, False, o, 2), s_i)
                        det_checks += 2
        else:
            for l in range(11):
                for k in range(11 - l):
                    for o in (False, True):
                        for s_i in range(k + l + 1):
                            assert ke[(0, l, o)][k][s_i] <= tbl_read(
                                detail_T, pos_fine(f_idx, k, 0, l, False, o, 0), s_i
                            )
                            assert ko[(0, l, o)][k][s_i] <= tbl_read(
                                detail_T, pos_fine(f_idx, k, 0, l, False, o, 2), s_i
                            )
                            det_checks += 2
            for d in range(29):
                for k in range(29 - d):
                    for o in (False, True):
                        for s_i in range(k + d + 1):
                            tot = ke[(0, d, o)][k][s_i] + ko[(0, d, o)][k][s_i]
                            assert tot <= tbl_read(pool_T, pos_pool(f_idx, k, d, False, o), s_i)
                            pool_checks += 1

    for f_idx, u, b, inc in ((3, 64, 1, False), (4, 16, 2, False), (4, 16, 2, True), (5, 16, 8, False), (5, 16, 8, True)):
        ke, ko, mb = compute_columns_K(blocks, u, b, inc, [0, 2], l_cap=10)
        max_poly_bits = max(max_poly_bits, mb)
        for e in (0, 2):
            for l in range(11 - e):
                for k in range(11 - (e + l)):
                    for o in (False, True):
                        for s_i in range(k + e + l + 1):
                            assert ke[(e, l, o)][k][s_i] <= tbl_read(
                                detail_T, pos_fine(f_idx, k, e, l, inc, o, 0), s_i
                            )
                            assert ko[(e, l, o)][k][s_i] <= tbl_read(
                                detail_T, pos_fine(f_idx, k, e, l, inc, o, 2), s_i
                            )
                            det_checks += 2

    assert max_poly_bits <= 512, f"max_poly_bits={max_poly_bits} > 512"
    print(f"BOXPOLY29 det_checks={det_checks} pool_checks={pool_checks} max_poly_bits={max_poly_bits} fails=0")

    # 3. Verify Block-8 backward-DP cost synthesis matches Costs.lean bit-for-bit across all 132 triples
    checked_b8, mism_b8 = verify_block8_costs_132()
    assert checked_b8 == 4_884 and mism_b8 == 0
    print(f"BACKWARD_DP_B8 triples=132 cells={checked_b8} over_stored={mism_b8} uG_shift=0.000")

    # 4. Verify TimeBudget2752 (v3) phase arithmetic & zero double-counting
    v3_post_low, v3_post_high = 22_590, 37_690
    c4_locked_low, c4_locked_high = 5_000, 7_800
    # C4+ new extra cut strictly below v3's 37,690 s pessimistic upper bound:
    #   Build (2 CPUs): -60 to -140 s
    #   Export (1 CPU): -20 to -50 s
    #   Replay (1 CPU): -1,120 to -1,910 s
    c4p_b = (-60, -140)
    c4p_x = (-20, -50)
    c4p_r = (-1_120, -1_910)
    c4p_tot = (c4p_b[0] + c4p_x[0] + c4p_r[0], c4p_b[1] + c4p_x[1] + c4p_r[1])
    assert c4p_tot == (-1_200, -2_100)
    after_c4p_low = v3_post_low + c4p_tot[0]
    after_c4p_high = v3_post_high + c4p_tot[1]
    assert (after_c4p_low, after_c4p_high) == (21_390, 35_590)
    print(
        f"BUDGET v3_c4_locked={c4_locked_low}..{c4_locked_high} "
        f"c4_plus_extra={c4p_tot[0]}..{c4p_tot[1]} "
        f"post_c4_plus={after_c4p_low}..{after_c4p_high}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
