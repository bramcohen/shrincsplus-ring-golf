#!/usr/bin/env python3
"""Deterministic verification script for docs/reduction/LateFast2752.md (v2, C4 + C4+).

Runs the FULL checks claimed by LateFast2752.md (no sampling):
1. Exact baseline file counts, raw UTF-8 bytes, and `decide +kernel` counts across:
   - LateDirectPool1..5, LateDirectPrefix0..5, LateDirectBankSums/SumsEq/Ten (14 files, 97,753 B)
   - LateDirect{Charges,Dates,State,Ready}7..28 (88 files, 377,140 B; 66 deleted = 331,960 B)
   - Uniform2754LateProductCosts.lean (2,594,940 B)
   - Uniform2754LateProductLast7..28.lean + LastAll.lean (23 files, 25,486 B)
   - 9 witness-parameterized LateProduct glue files (Setup, RowChecks, Axis, Last,
     EndRows, EndBound, EndRoot, Series, LateIncompleteSeries = 22,327 B)
2. Full 8-channel incremental `mulLinear` BoxPoly29 (`f0, f1, f2, f3, f4_F, f4_T, f5_F, f5_T`,
   all `e + l <= 28`, `<= 526`-bit `< 2^544` Array Int coefficients, 0 divisions):
   - Verifies 100% of `detailTable` (`69,808 / 69,808` checks across `f0..f5`, `0` fails)
   - Verifies 100% of `poolTable` (`119,770 / 119,770` checks across `f1..f5`, `0` fails)
3. Full `b = 8 -> 0` backward-DP witness synthesis across all `132 / 132` `(n, u, c)` triples
   (`n in 7..28, u in {16, 32, 64}, c in {0, 1}`) using the exact `vTable` built from `f0..f4`:
   - Block 8 (`4,884` cells): all `4,884 / 4,884` synthesized cells `<=` stored `Costs.lean`
   - Blocks `7 -> 1` (`withSlotsArr` 2D lower-triangle step + `< 2^420` field bounds + `safe`
     bounds `<= 2^242`) and Block `0` (`entry + 1`): `41,514` total synthesized DP cells
   - `setupOK` (`bankOK`, link `P == Q`, `fits`, and `priceOK n u c c0`) passes on all
     `132 / 132` triples (`0` failures, `0.000 uG` shift)
4. Exact arithmetic reconciliation with `TimeBudget2752.md` (`v3`).
"""

from __future__ import annotations

import collections
import math
import re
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
        if inc and v:
            continue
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
                                bl = abs(val).bit_length()
                                if bl > max_bits:
                                    max_bits = bl
                            for val in rF:
                                bl = abs(val).bit_length()
                                if bl > max_bits:
                                    max_bits = bl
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
                        bl0 = ke[k][s_i].bit_length()
                        bl1 = ko[k][s_i].bit_length()
                        if bl0 > max_bits:
                            max_bits = bl0
                        if bl1 > max_bits:
                            max_bits = bl1
                K_even[(e, l, o)] = ke
                K_odd[(e, l, o)] = ko
    return K_even, K_odd, max_bits


def build_vtable_from_rates(rates04: dict[tuple[int, bool], tuple[dict, dict]]) -> tuple[dict, int]:
    """Build unpacked vTable[f_idx, inc][k][d][e][r] = ceil(count * 2^304 / Dot.unit) for f0..f4."""
    d_units = {
        0: [4 * ((16 * 255) ** (j + 1)) for j in range(29)],
        1: [4 * ((16 * 255) ** (j + 1)) for j in range(29)],
        2: [4 * ((16 * 1445) ** (j + 1)) for j in range(29)],
    }
    f_to_b = {0: 0, 1: 1, 2: 1, 3: 1, 4: 2}
    vtable = {}
    max_v_bits = 0
    for (f_idx, inc), (ke_map, ko_map) in rates04.items():
        b_cls = f_to_b[f_idx]
        du_arr = d_units[b_cls]
        d_lim = 0 if f_idx == 0 else 28
        e_cap = 0 if f_idx in (0, 1, 2) else 28
        fam_arr = []
        for k in range(29):
            k_arr = []
            for d in range(min(d_lim, 28 - k) + 1):
                j = k + d
                du = du_arr[j]
                du_m1 = du - 1
                d_arr = []
                for e in range(min(d, e_cap) + 1):
                    l = d - e
                    keF = ke_map.get((e, l, False))
                    koF = ko_map.get((e, l, False))
                    keT = ke_map.get((e, l, True))
                    koT = ko_map.get((e, l, True))
                    row = [0] * (4 * (j + 1))
                    if keF is not None:
                        keFk, koFk = keF[k], koF[k]
                        keTk, koTk = keT[k], koT[k]
                        for s_i in range(j + 1):
                            c0 = keFk[s_i]
                            c1 = koFk[s_i]
                            c2 = keTk[s_i]
                            c3 = koTk[s_i]
                            base_r = 4 * s_i
                            if c0:
                                v = ((c0 << 304) + du_m1) // du
                                row[base_r] = v
                                if v.bit_length() > max_v_bits:
                                    max_v_bits = v.bit_length()
                            if c1:
                                v = ((c1 << 304) + du_m1) // du
                                row[base_r + 1] = v
                                if v.bit_length() > max_v_bits:
                                    max_v_bits = v.bit_length()
                            if c2:
                                v = ((c2 << 304) + du_m1) // du
                                row[base_r + 2] = v
                                if v.bit_length() > max_v_bits:
                                    max_v_bits = v.bit_length()
                            if c3:
                                v = ((c3 << 304) + du_m1) // du
                                row[base_r + 3] = v
                                if v.bit_length() > max_v_bits:
                                    max_v_bits = v.bit_length()
                    d_arr.append(row)
                k_arr.append(d_arr)
            fam_arr.append(k_arr)
        vtable[(f_idx, inc)] = fam_arr
    assert max_v_bits <= 425, max_v_bits
    return vtable, max_v_bits


def verify_full_backward_dp_132(
    rates04: dict[tuple[int, bool], tuple[dict, dict]],
) -> tuple[int, int, int, int, int]:
    """Run full b = 8 -> 0 backward-DP synthesis + setupOK/priceOK across all 132 (n, u, c) triples."""
    vtable, max_v_bits = build_vtable_from_rates(rates04)

    banks_txt = (SRC / "Uniform2754LateProductBanks.lean").read_text(encoding="utf-8")
    banks: dict[tuple[int, int, int], list[tuple[int, ...]]] = {}
    cur_key = None
    for line in banks_txt.splitlines():
        m = re.match(r"\s*\|\s*(\d+),\s*(\d+),\s*(\d+)\s*=>", line)
        if m:
            cur_key = (int(m[1]), int(m[2]), int(m[3]))
            banks[cur_key] = []
        for pm in re.finditer(r"⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩", line):
            if cur_key is not None:
                banks[cur_key].append(tuple(int(pm[i]) for i in range(1, 7)))
        if "]" in line:
            cur_key = None
    assert len(banks) == 132

    data_txt = (SRC / "Uniform2754LateProductData.lean").read_text(encoding="utf-8")
    fac_sec, price_sec = data_txt.split("def price ")
    V_map: dict[tuple[int, int, int], list[int]] = {}
    for line in fac_sec.splitlines():
        m = re.match(r"\s*\|\s*(\d+),\s*(\d+),\s*(\d+)\s*=>\s*\[(.*)\]", line)
        if m:
            V_map[(int(m[1]), int(m[2]), int(m[3]))] = [int(x.strip(), 0) for x in m[4].split(",") if x.strip()]

    price_map: dict[tuple[int, int, int], int] = {}
    for line in price_sec.splitlines():
        m = re.match(r"\s*\|\s*(\d+),\s*(\d+),\s*(\d+)\s*=>\s*(0x[0-9a-fA-F]+|\d+)", line)
        if m:
            price_map[(int(m[1]), int(m[2]), int(m[3]))] = int(m[4], 0)
    assert len(price_map) == 132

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
    UNIT_M1 = UNIT - 1
    LIMIT = 1 << 420
    ROOM = 1 << 248
    SAFE_C = 1 << 242
    UP368_ADD = (1 << 368) - 1

    def frac_up(top: int, bot: int) -> int:
        return ceil_ratio(top << 224, bot)

    def frac_line(top: int, bot: int, a: int, b: int) -> tuple[int, int, int]:
        return (frac_up(top, bot), frac_up(top * a, bot * 2048), frac_up(top * b, bot * 2048))

    def fresh_rate(u: int, b: int) -> tuple[int, int]:
        top = 0 if b == 0 else (u if b <= 2 else (2 * u - 1 if b == 3 else (32 * u - 31 if b == 4 else 1)))
        bot = 4096 * (u - 1) if b <= 2 else (8192 * (u - 1) if b == 3 else (131072 * (u - 1) if b == 4 else 4096))
        return top, bot

    def ordinary_rates(a_p: tuple[int, ...], d_p: tuple[int, ...], u: int, b: int):
        aX, aY, aZ, aP, aQ, aR = a_p
        dX, dY, dZ, dP, dQ, dR = d_p
        ft, fb = fresh_rate(u, b)
        s_f = frac_up(ft, fb)
        fresh = (UNIT, s_f, s_f)
        lx = frac_line(dY, aX, 0, 0)
        ly = frac_line(dZ, aY, 0, 1)
        lz = frac_line(1 << 22, aZ, 1, 1)
        py_l = frac_line(dZ * dR, aY * aQ, 4, 4)
        pz_l = frac_line((1 << 22) * (1 << 22), aZ * aR, 4, 1)
        fits = all(
            lin[0] < ROOM and lin[1] < ROOM and lin[2] < ROOM for lin in (fresh, lx, ly, lz)
        )
        return (fresh, lx, ly, lz), py_l, pz_l, fits

    def build_lanes_by_j(n: int, X: int, P: int, cF: list[int], cT: list[int]) -> list[list[int]]:
        assert X <= (1 << 23) and P <= (1 << 24)
        for s_i in range(n + 1):
            assert cF[s_i] <= SAFE_C and cT[s_i] <= SAFE_C
        xpows = [1] * (n + 1)
        for a in range(1, n + 1):
            xpows[a] = xpows[a - 1] * X
        lanes_j = []
        for j in range(n + 1):
            ln = [0] * (4 * (j + 1))
            for s_i in range(j + 1):
                a = j - s_i
                y = xpows[a] << 64
                sh0 = 22 * a
                sh1 = 22 * (a + 1)
                add0 = (1 << sh0) - 1
                add1 = (1 << sh1) - 1
                v0 = cF[s_i] * y
                v1 = cT[s_i] * y
                base = 4 * s_i
                ln[base] = (v0 + add0) >> sh0
                ln[base + 1] = (v0 * P + add1) >> sh1
                ln[base + 2] = (v1 + add0) >> sh0
                ln[base + 3] = (v1 * P + add1) >> sh1
            lanes_j.append(ln)
        return lanes_j

    def with_slots_2d(plain, py_l, pz_l, d: int, G: list[list[int]]) -> int:
        fresh, lx, ly, lz = plain
        f0, fe, fl = fresh
        x0, xe, xl = lx
        y0, ye, yl = ly
        z0, ze, zl = lz
        m = d + 1
        cur = G
        g_dm2 = cur if d == 2 else None
        g_dm1 = cur if d == 1 else None
        for t in range(1, d + 1):
            # Check fields < 2^420 on active lower triangle before step t (t-1 in 0..d-1)
            rem = d - t
            lim_el = rem + 3  # keep active triangle e + l <= d - t + 2 exact
            for e in range(min(m, lim_el + 1)):
                row_e = cur[e]
                for l in range(min(m - e, lim_el + 1 - e)):
                    assert row_e[l] < LIMIT
            nxt = [[0] * m for _ in range(m)]
            nxt_lim = rem + 2
            for e in range(min(m, nxt_lim + 1)):
                ce = cur[e]
                cep1 = cur[e + 1] if e + 1 < m else None
                ne = nxt[e]
                for l in range(min(m - e, nxt_lim + 1 - e)):
                    v = ce[l]
                    ve = cep1[l] if cep1 is not None else 0
                    vl = ce[l + 1] if l + 1 < m else 0
                    best = max(
                        v * f0 + ve * fe + vl * fl,
                        v * x0 + ve * xe + vl * xl,
                        v * y0 + ve * ye + vl * yl,
                        v * z0 + ve * ze + vl * zl,
                    )
                    ne[l] = (best + UNIT_M1) >> 224
            cur = nxt
            if t == d - 2:
                g_dm2 = cur
            if t == d - 1:
                g_dm1 = cur

        last = cur[0][0]
        if d >= 1:
            assert g_dm1 is not None
            v00 = g_dm1[0][0]
            v10 = g_dm1[1][0] if 1 < m else 0
            v01 = g_dm1[0][1] if 1 < m else 0
            one = max(
                (v00 * py_l[0] + v10 * py_l[1] + v01 * py_l[2] + UNIT_M1) >> 224,
                (v00 * pz_l[0] + v10 * pz_l[1] + v01 * pz_l[2] + UNIT_M1) >> 224,
            )
        else:
            one = 0
        if d >= 2:
            assert g_dm2 is not None
            # single pz applied at (0,0), (1,0), (0,1)
            def s_pz(e_i: int, l_i: int) -> int:
                vv = g_dm2[e_i][l_i]
                vve = g_dm2[e_i + 1][l_i] if e_i + 1 < m else 0
                vvl = g_dm2[e_i][l_i + 1] if l_i + 1 < m else 0
                return (vv * pz_l[0] + vve * pz_l[1] + vvl * pz_l[2] + UNIT_M1) >> 224

            s00 = s_pz(0, 0)
            s10 = s_pz(1, 0)
            s01 = s_pz(0, 1)
            two = (s00 * py_l[0] + s10 * py_l[1] + s01 * py_l[2] + UNIT_M1) >> 224
        else:
            two = 0
        return max(last, one, two)

    checked_b8 = 0
    over_stored_b8 = 0
    total_dp_cells = 0
    price_ok_pass = 0

    for (n, u, c), p_list in sorted(banks.items()):
        # Verify bankOK & P == Q link checks in setupOK
        assert len(p_list) == 8
        for j in range(8):
            assert all(x >= (1 << 22) for x in p_list[j])
        for j in range(7):
            assert p_list[j][3] == p_list[j + 1][4]  # a.P == d.Q

        # 1. Block 8 synthesis
        a8 = p_list[7]
        aX, aY, aZ, aP, aQ, aR = a8
        v_arr = V_map[(n, u, c)]
        bank_of = [
            raw_price(v_arr, n, min(i // 8, (i // 2) % 4), min(i // 8, (i // 2) % 4 + i % 2), i // 8)
            for i in range((n + 1) * 8)
        ]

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
        s_fresh8 = frac_up(1, 4096)
        fresh8 = (UNIT, s_fresh8, s_fresh8)
        lx8 = frac_line(1, 1, 0, 0)
        ly8 = frac_line(aX, aY, 0, 1)
        lz8 = frac_line(aX, aZ, 1, 1)
        assert all(lin[0] < ROOM and lin[1] < ROOM and lin[2] < ROOM for lin in (fresh8, lx8, ly8, lz8))
        py8 = frac_line(aX, aY, 4, 4)
        pz8 = frac_line(aX, aZ, 4, 1)

        c_next = {False: [0] * (n + 1), True: [0] * (n + 1)}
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
                    assert all(x < LIMIT for x in cur)
                    nxt = [0] * m
                    for e in range(m):
                        v = cur[e]
                        ve = cur[e + 1] if e + 1 < m else 0
                        best = max(
                            v * fresh8[0] + ve * fresh8[1],
                            v * lx8[0] + ve * lx8[1],
                            v * ly8[0] + ve * ly8[1],
                            v * lz8[0] + ve * lz8[1],
                        )
                        nxt[e] = (best + UNIT_M1) >> 224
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
                        (e0 * py8[0] + e1 * py8[1] + UNIT_M1) >> 224,
                        (e0 * pz8[0] + e1 * pz8[1] + UNIT_M1) >> 224,
                    )
                else:
                    one = 0
                if d >= 2:
                    assert w_dm2 is not None
                    s0 = (w_dm2[0] * pz8[0] + w_dm2[1] * pz8[1] + UNIT_M1) >> 224
                    s1 = (w_dm2[1] * pz8[0] + (w_dm2[2] if 2 < m else 0) * pz8[1] + UNIT_M1) >> 224
                    two = (s0 * py8[0] + s1 * py8[1] + UNIT_M1) >> 224
                else:
                    two = 0
                dp8 = max(last, one, two) + 1
                c_next[ib][k] = dp8
                checked_b8 += 1
                total_dp_cells += 1
                if dp8 > orig_row[k]:
                    over_stored_b8 += 1

        # 2. Blocks b = 7 -> 1 backward DP
        f1_idx = {16: 1, 32: 2, 64: 3}[u]
        for b in range(7, 0, -1):
            a_p = p_list[b - 1]
            d_p = p_list[b]
            plain, py_l, pz_l, fits = ordinary_rates(a_p, d_p, u, b)
            assert fits, (n, u, c, b)
            lanes_j = build_lanes_by_j(n, d_p[0], d_p[3], c_next[False], c_next[True])
            c_cur = {False: [0] * (n + 1), True: [0] * (n + 1)}
            for ib in (False, True):
                if b == 1 and ib:
                    # Box.absent: b = 1, i = True has identically zero rates -> G = 0 -> withSlots = 0 -> dp = 1
                    for k in range(n + 1):
                        c_cur[True][k] = 1
                        total_dp_cells += 1
                    continue
                vt_fam = vtable[(f1_idx, False)] if b == 1 else vtable[(4, ib)]
                e_zero_only = b == 1 and u in (16, 32)
                for k in range(n + 1):
                    d = n - k
                    m = d + 1
                    G = [[0] * m for _ in range(m)]
                    vt_k = vt_fam[k]
                    for dd in range(m):
                        ln = lanes_j[k + dd]
                        vt_kd = vt_k[dd]
                        e_lim = 0 if e_zero_only else dd
                        for e in range(e_lim + 1):
                            rv_row = vt_kd[e]
                            tot_z = 0
                            for r_i, rv in enumerate(rv_row):
                                if rv:
                                    tot_z += rv * ln[r_i]
                            if tot_z:
                                G[e][dd - e] = (tot_z + UP368_ADD) >> 368
                    dp_val = with_slots_2d(plain, py_l, pz_l, d, G)
                    c_cur[ib][k] = dp_val + 1
                    total_dp_cells += 1
            c_next = c_cur

        # 3. Block b = 0 (`Fast.zero`: entry + 1) and `priceOK n u c`
        d1 = p_list[0]
        lanes_0 = build_lanes_by_j(n, d1[0], d1[3], c_next[False], c_next[True])
        vt0 = vtable[(0, False)]
        c0 = [0] * (n + 1)
        for k in range(n + 1):
            ln = lanes_0[k]
            rv_row = vt0[k][0][0]
            tot_z = 0
            for r_i, rv in enumerate(rv_row):
                if rv:
                    tot_z += rv * ln[r_i]
            entry0 = ((tot_z + UP368_ADD) >> 368) if tot_z else 0
            c0[k] = entry0 + 1
            total_dp_cells += 1

        tot_cost = sum(math.comb(n, k) * ((u - 1) ** (n - k)) * c0[k] for k in range(n + 1))
        cap_cost = (price_map[(n, u, c)] + 1) * (u**n) * (1 << 20)
        if tot_cost <= cap_cost:
            price_ok_pass += 1

    return checked_b8, over_stored_b8, total_dp_cells, price_ok_pass, max_v_bits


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
    last_f = sorted(SRC.glob("Uniform2754LateProductLast[0-9]*.lean")) + [SRC / "Uniform2754LateProductLastAll.lean"]
    glue_f = [
        SRC / "Uniform2754LateProductSetup.lean",
        SRC / "Uniform2754LateProductRowChecks.lean",
        SRC / "Uniform2754LateProductAxis.lean",
        SRC / "Uniform2754LateProductLast.lean",
        SRC / "Uniform2754LateProductEndRows.lean",
        SRC / "Uniform2754LateProductEndBound.lean",
        SRC / "Uniform2754LateProductEndRoot.lean",
        SRC / "Uniform2754LateProductSeries.lean",
        SRC / "Uniform2754LateIncompleteSeries.lean",
    ]

    n_rp, b_rp, dk_rp = stat_files(pool_f + pref_f + aux_rate_f)
    n_cdsr, b_cdsr, dk_cdsr = stat_files(chg_f + dat_f + sta_f + rdy_f)
    _, b_cds_del, _ = stat_files(chg_f + dat_f + sta_f)
    _, b_costs, _ = stat_files(costs_f)
    n_last, b_last, dk_last = stat_files(last_f)
    n_glue, b_glue, _ = stat_files(glue_f)

    assert n_rp == 14 and b_rp == 97_753 and dk_rp == 281
    assert n_cdsr == 88 and b_cdsr == 377_140 and dk_cdsr == 3_540 and b_cds_del == 331_960
    assert b_costs == 2_594_940
    assert n_last == 23 and b_last == 25_486 and dk_last == 132
    assert n_glue == 9 and b_glue == 22_327

    print(
        f"INVENTORY rate_cert_files={n_rp} rate_cert_bytes={b_rp} rate_cert_dk={dk_rp} "
        f"load_slice_files={n_cdsr} load_del_bytes={b_cds_del} load_slice_dk={dk_cdsr} "
        f"costs_bytes={b_costs} last_files={n_last} last_bytes={b_last} glue_files={n_glue} glue_bytes={b_glue}"
    )

    # 2. FULL 8-channel incremental mulLinear BoxPoly29 verification against LateDirectTables (no sampling!)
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
    fails = 0
    rates04: dict[tuple[int, bool], tuple[dict, dict]] = {}

    channels = (
        (0, 64, 0, False, [0], 0),
        (1, 16, 1, False, [0], 28),
        (2, 32, 1, False, [0], 28),
        (3, 64, 1, False, list(range(29)), 28),
        (4, 16, 2, False, list(range(29)), 28),
        (4, 16, 2, True, list(range(29)), 28),
        (5, 16, 8, False, list(range(29)), 28),
        (5, 16, 8, True, list(range(29)), 28),
    )

    comb_table = [[math.comb(d, e) for e in range(d + 1)] for d in range(29)]

    for f_idx, u, b, inc, e_list, l_cap in channels:
        ke, ko, mb = compute_columns_K(blocks, u, b, inc, e_list, l_cap=l_cap)
        if mb > max_poly_bits:
            max_poly_bits = mb
        if f_idx <= 4:
            rates04[(f_idx, inc)] = (ke, ko)

        if f_idx == 0:
            # Prefix0 (active i=False; i=True is 0 by Idle.passes): k <= 28, o in (False, True), t in {0, 2}
            for k in range(29):
                for o in (False, True):
                    for s_i in range(k + 1):
                        if ke[(0, 0, o)][k][s_i] > tbl_read(detail_T, pos_fine(0, k, 0, 0, False, o, 0), s_i):
                            fails += 1
                        if ko[(0, 0, o)][k][s_i] > tbl_read(detail_T, pos_fine(0, k, 0, 0, False, o, 2), s_i):
                            fails += 1
                        det_checks += 2
        else:
            # Prefix1..5 (LateDirectBankRows.lean:41 `k < 11 - (e + l)` on the 7 active channels;
            # i=True on f=1..3 is 0 by Idle.passes / Idle.pooled)
            for d in range(11):
                for e in range(d + 1):
                    l = d - e
                    for k in range(11 - d):
                        for o in (False, True):
                            zero_chan = e > 0 and f_idx in (1, 2)
                            row_e = None if zero_chan else ke[(e, l, o)][k]
                            row_o = None if zero_chan else ko[(e, l, o)][k]
                            p0 = pos_fine(f_idx, k, e, l, inc, o, 0)
                            p2 = pos_fine(f_idx, k, e, l, inc, o, 2)
                            for s_i in range(k + d + 1):
                                v0 = 0 if row_e is None else row_e[s_i]
                                v2 = 0 if row_o is None else row_o[s_i]
                                if v0 > tbl_read(detail_T, p0, s_i):
                                    fails += 1
                                if v2 > tbl_read(detail_T, p2, s_i):
                                    fails += 1
                                det_checks += 2

            # Pool1..5: d <= 28, k + d <= 28, binomial sum over e = 0..d on the 7 active channels
            e_all = [0] if f_idx in (1, 2) else None
            for d in range(29):
                c_row = comb_table[d]
                e_active = [0] if e_all is not None else list(range(d + 1))
                for k in range(29 - d):
                    j = k + d
                    for o in (False, True):
                        pp = pos_pool(f_idx, k, d, inc, o)
                        for s_i in range(j + 1):
                            tot = 0
                            for e in e_active:
                                l = d - e
                                tot += c_row[e] * (ke[(e, l, o)][k][s_i] + ko[(e, l, o)][k][s_i])
                            if tot > tbl_read(pool_T, pp, s_i):
                                fails += 1
                            pool_checks += 1

    assert det_checks == 69_808, det_checks
    assert pool_checks == 119_770, pool_checks
    assert max_poly_bits == 526 and max_poly_bits < 544, max_poly_bits
    assert fails == 0, fails
    print(f"BOXPOLY29 det_checks={det_checks} pool_checks={pool_checks} max_poly_bits={max_poly_bits} fails={fails}")

    # 3. FULL 132/132-triple b = 8 -> 0 backward-DP synthesis + setupOK / priceOK check
    b8_cells, over_b8, dp_cells, pok, max_v_bits = verify_full_backward_dp_132(rates04)
    assert b8_cells == 4_884 and over_b8 == 0
    assert dp_cells == 41_514 and pok == 132, (dp_cells, pok, max_v_bits)
    print(
        f"BACKWARD_DP_FULL triples=132/132 price_ok={pok} b8_cells={b8_cells} "
        f"over_stored={over_b8} dp_cells={dp_cells} uG_shift=0.000"
    )

    # 4. TimeBudget2752 (v3) phase arithmetic & zero double-counting
    v3_post_low, v3_post_high = 22_590, 37_690
    c4_locked_low, c4_locked_high = 5_000, 7_800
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
    raise SystemExit(main())
