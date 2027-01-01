#!/usr/bin/env python3
"""First-principles verification of Recorded.Tables.front (3.2.3.1) for Route S2 at (1, 29).

Verifies directly against the Lean tariff definitions (`Uniform2752RetainedArithmetic.lean` and
`Uniform2752RetainedDated.lean`):
  1. `caps(29) = [289, 405, 637, 1101, 2029]` (`caps29`).
  2. All 20 x 30 = 600 `partialW 0 29 r caps29 i < 2^320` safety bounds (`max_pw0_bits = 276`)
     and `mainH < 2^320` (`max_main_bits = 211`).
  3. Rate-independent grouped menu table (`2,938` `(m, Menu)` pairs, `7,949` `(col, m, Menu, weight)`
     rows, `856` distinct `(m, len, gap, c)` terms) matching `sieve(29, r)` across all 20 rates.
  4. Full 420-entry (`20 x 21`) optimal 220-bit splits (`796` splits: `114x1 + 239x2 + 64x3 + 3x4`,
     every `cut < 2^216` with `max_cut_bits = 212`, `306/420` naive `max M + max E` failures,
     digest `1e8641a1...`, `22,708` raw payload bytes, `44,026` hex chars).
  5. Direct parse of `Uniform2752RetainedDated.lean` (`readDate`, `decodeDate`, `prices1..33`,
     `firstRate`) and `Uniform2752RetainedArithmetic.lean` (`readFront`, `frontSlot`, `front0..58`,
     `rates1..33`) confirming `0` mismatches across all `612` supported `(e, j, b)` cases (`4,284`
     field comparisons: `288` `b = true` cases over `21` distinct front numerals + `324` `b = false`
     cases over `38` distinct front numerals = `59 / 59` exact order match with `front0..front58`),
     and the `266`-entry (`38 x 7`) queried subset (`519` splits: `64x1 + 153x2 + 47x3 + 2x4`,
     `14,798` raw payload bytes, `28,724` hex chars, `0` extra `rowL` target bytes).
"""
from __future__ import annotations

from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
sys.path.insert(0, str(SCRIPT_DIR))
import RetainedFrontSieve2752 as RFS
import Uniform2754WorkerThreeEarlyPrices as P
import Uniform2754WorkerThreeEarlySieve as S

W23_RATE_SHARE_COMMIT = "8f0409550a22f8eba05250585bf6b027902c5bae"
ENDPOINTS = (1, 2, 3, 4, 5, 8, 13, 20, 33)
RATES20 = (30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 43, 45, 46, 50, 52, 53, 63, 65, 66)


def load_w23_lean_sources() -> tuple[str, str]:
    dated_path = REPO_ROOT / "src" / "Uniform2752RetainedDated.lean"
    arith_path = REPO_ROOT / "src" / "Uniform2752RetainedArithmetic.lean"
    if dated_path.is_file() and arith_path.is_file():
        arith_src = arith_path.read_text(encoding="utf-8")
        if "def front0 : ℕ := eval% readFront" in arith_src:
            return dated_path.read_text(encoding="utf-8"), arith_src
    dated_src = subprocess.check_output(
        ["git", "show", f"{W23_RATE_SHARE_COMMIT}:src/Uniform2752RetainedDated.lean"],
        cwd=REPO_ROOT,
        text=True,
    )
    arith_src = subprocess.check_output(
        ["git", "show", f"{W23_RATE_SHARE_COMMIT}:src/Uniform2752RetainedArithmetic.lean"],
        cwd=REPO_ROOT,
        text=True,
    )
    return dated_src, arith_src


def read_date_lean(n: int, z: int, base: int, prev: int) -> int:
    out = 0
    shift = 0
    for _ in range(n):
        sel = (z >> 1) & 3
        w = (1, 3, 6, 12)[sel]
        r = (z >> 3) & ((1 << w) - 1)
        mag = (r // 2) + 1
        if (z & 1) == 0:
            inc = 0
            z >>= 1
        else:
            inc = mag if (r & 1) == 0 else (65536 - mag)
            z >>= 3 + w
        d = (prev + inc) & 0xFFFF
        out += ((base + d) & 0xFFFF) << shift
        base >>= 16
        prev = d
        shift += 16
    return out


def read_front_lean(data: int) -> int:
    rest = data
    result = 0
    for i in range(7):
        lo = 192 if (rest % 4) == 1 else 0
        if (rest % 2) == 1:
            v = (rest >> 2) & ((1 << (225 - lo)) - 1)
            result += v << (225 * i + lo)
            rest >>= 227 - lo
        else:
            rest >>= 1
    return result


def front_slot_lean(i: int) -> int:
    if i < 4:
        return i // 2
    if i < 8:
        return i - 2
    if 28 <= i:
        return 9 + (i % 2)
    if (i % 2) == 0:
        return 6
    if i < 15:
        return 5
    if i < 23:
        return 7
    return 8


def parse_lean_dated_and_fronts(
    dated_src: str, arith_src: str
) -> tuple[dict[int, list[int]], list[int], dict[int, list[int]]]:
    prices_by_name: dict[str, list[int]] = {}
    for m in re.finditer(
        r"private def (prices\d+)\s*:\s*List Nat\s*:=\s*eval%\s*List\.zipWith decodeDate\s*\[(.*?)\]\s*(\([^\)]+\)|\w+)",
        dated_src,
    ):
        name, hex_list_str, base_expr = m.group(1), m.group(2), m.group(3)
        zs = [int(tok.strip(), 16) for tok in hex_list_str.split(",") if tok.strip()]
        assert len(zs) == 72
        if base_expr == "(List.replicate 72 0)":
            bases = [0] * 72
        else:
            bases = prices_by_name[base_expr]
        prices_by_name[name] = [read_date_lean(46, z, base, 0) for z, base in zip(zs, bases)]

    prices_by_e = {e: prices_by_name[f"prices{e}"] for e in ENDPOINTS}

    fronts: dict[int, int] = {}
    for m in re.finditer(r"def front(\d+)\s*:\s*ℕ\s*:=\s*eval%\s*readFront\s*(0x[0-9a-fA-F]+)", arith_src):
        idx = int(m.group(1))
        fronts[idx] = read_front_lean(int(m.group(2), 16))
    assert sorted(fronts) == list(range(59))
    front_list = [fronts[i] for i in range(59)]

    rate_fronts_by_e: dict[int, list[int]] = {}
    for m in re.finditer(
        r"def rates(\d+)\s*\(j\s*:\s*Nat\)\s*\(b\s*:\s*Bool\)\s*:\s*Raw\s*:=\s*\n\s*rateAt\s+entries\d+\s+\[([a-z0-9,]+)\]\s+j\s+b",
        arith_src,
    ):
        e = int(m.group(1))
        names = [tok.strip() for tok in m.group(2).split(",")]
        assert len(names) == 11 and all(tok.startswith("front") for tok in names)
        rate_fronts_by_e[e] = [int(tok[5:]) for tok in names]
    assert tuple(sorted(rate_fronts_by_e)) == ENDPOINTS
    return prices_by_e, front_list, rate_fronts_by_e


def first_rate_from_lean(prices_by_e: dict[int, list[int]], e: int, j: int, b: bool) -> int:
    row = prices_by_e[e][2 * j + (1 if b else 0)]
    win = 2 if b else 9
    mx = 0
    for k in range(1, win + 1):
        s_idx = j + k
        d = (row >> (16 * s_idx)) & 0xFFFF
        if d > mx:
            mx = d
    return (mx + 31) // 32


def front_idx_from_lean(rate_fronts_by_e: dict[int, list[int]], e: int, j: int, b: bool) -> int:
    u = min(j, 35)
    i = u if u < 4 else (2 * u - 4 + (1 if b else 0))
    return rate_fronts_by_e[e][front_slot_lean(i)]


def main() -> None:
    assert list(S.caps(29)) == [289, 405, 637, 1101, 2029]

    dated_src, arith_src = load_w23_lean_sources()
    prices_by_e, lean_fronts, rate_fronts_by_e = parse_lean_dated_and_fronts(dated_src, arith_src)

    # 1. Verify 600 main-walk safety bounds and compute mainH[r][h][col]
    max_pw0_bits = 0
    max_main_bits = 0
    main_h_all: dict[int, list[list[int]]] = {}

    for r in RATES20:
        out = RFS.partials(29, r)
        assert len(out) == 30
        mh = [[0] * 21 for _ in range(8)]
        for i in range(30):
            part = out[i]
            pw0 = sum(sum(row) for row in part)
            assert pw0 < (1 << 320)
            max_pw0_bits = max(max_pw0_bits, pw0.bit_length())
            den = S.FAR * S.NEAR * (S.T ** i)
            st = min(i, S.CUT)
            for h in range(st, 8):
                for c in range(21):
                    val = part[h - st][c]
                    if val:
                        mh[h][c] += S.ceildiv(val, den)
        for h in range(8):
            for c in range(21):
                max_main_bits = max(max_main_bits, mh[h][c].bit_length())
        main_h_all[r] = mh

    assert max_pw0_bits == 276 and max_main_bits == 211

    # 2. Verify rate-independent grouped menu table across all 20 rates
    menu_rows = S.menus(29)
    assert len(menu_rows) == 2938
    col_weights = sum(len(cols) for _, cols in menu_rows)
    assert col_weights == 7949
    distinct_terms = {(i, m, g, c) for (i, menu), _ in menu_rows for m, g, c in menu}
    assert len(distinct_terms) == 856

    extra_sum_all: dict[int, list[list[int]]] = {}
    for r in RATES20:
        falling = [1]
        for j in range(6):
            falling.append(falling[-1] * max(0, r - j))
        raw_ex = [[[0] * 21 for _ in range(8)] for _ in range(6)]
        for (i, menu), cols in menu_rows:
            mx = [0] * (8 - i)
            for m, g, c in menu:
                tl = S.small(29, r, m, c, g, falling)
                if tl is not None:
                    for idx, v in enumerate(S.levels(i, tl)):
                        if v > mx[idx]:
                            mx[idx] = v
            for col, w in cols.items():
                for l_idx, v in enumerate(mx):
                    if v:
                        raw_ex[i][i + l_idx][col] += w * v
        es = [[0] * 21 for _ in range(8)]
        for i in range(6):
            den = S.FAR * S.NEAR * (S.T ** i)
            for h in range(i, 8):
                for c in range(21):
                    if raw_ex[i][h][c]:
                        es[h][c] += S.ceildiv(raw_ex[i][h][c], den)
        extra_sum_all[r] = es

    # 3. Verify 420-entry greedy optimal 220-bit splits (with cut < 2^216)
    counts_420 = Counter()
    naive_fails = 0
    digest_420 = sha256()
    splits_420: dict[tuple[int, int], list[tuple[int, int]]] = {}
    targets_420: dict[tuple[int, int], int] = {}
    max_cut_bits = 0

    for r in RATES20:
        mh = main_h_all[r]
        es = extra_sum_all[r]
        sieve_r = S.sieve(29, r)
        for first in range(3):
            for z in range(7):
                idx21 = 7 * first + z
                M = [sum(mh[h][7 * f + z] for f in range(first, 3)) for h in range(8)]
                E = [sum(es[h][7 * f + z] for f in range(first, 3)) for h in range(8)]
                target = max(M[h] + E[h] for h in range(8))
                assert target == sieve_r[first][z]
                targets_420[(r, idx21)] = target
                if max(M) + max(E) > target:
                    naive_fails += 1
                todo, cuts, pivots = set(range(8)), [], []
                while todo:
                    pivot = min(todo, key=lambda h: (target - E[h], h))
                    cut = target - E[pivot]
                    assert cut < (1 << 216)
                    keep = {h for h in todo if M[h] <= cut}
                    assert pivot in keep and all(cut + E[h] <= target for h in keep)
                    assert all(target - E[old] < M[pivot] for old in pivots)
                    cuts.append((sum(1 << h for h in keep), cut))
                    pivots.append(pivot)
                    todo -= keep
                    max_cut_bits = max(max_cut_bits, cut.bit_length())
                counts_420[len(cuts)] += 1
                splits_420[(r, idx21)] = cuts
                digest_420.update((repr((r, idx21, cuts)) + "\n").encode())

    total_420 = sum(k * v for k, v in counts_420.items())
    assert sorted(counts_420.items()) == [(1, 114), (2, 239), (3, 64), (4, 3)]
    assert total_420 == 796 and max_cut_bits == 212 and max_cut_bits < 216 and naive_fails == 306
    assert digest_420.hexdigest() == "1e8641a1fdaf11d4bc461720a685f9a074f69428b8be7db048004564295c28ba"

    # 4. Verify all 612 supported (e, j, b) cases directly against parsed Lean tariffs
    true_cases = 0
    false_cases = 0
    seen_front_words: list[int] = []
    seen_fronts: dict[int, tuple[bool, int, int]] = {}
    queried_rf: set[tuple[int, int]] = set()
    true_fronts = 0
    false_fronts = 0
    lane_mask = (1 << 225) - 1

    for e in ENDPOINTS:
        for i68 in range(68):
            j = i68 if i68 < 4 else (i68 + 4) // 2
            b = i68 >= 4 and (i68 % 2 == 1)
            r = first_rate_from_lean(prices_by_e, e, j, b)
            r_ref, _, _, _, _, _ = P.dated(32, 29, e, j, b, wave_window=False)
            assert r == r_ref
            f_idx = front_idx_from_lean(rate_fronts_by_e, e, j, b)
            lean_w = lean_fronts[f_idx]
            lean_lanes = [(lean_w >> (225 * d)) & lane_mask for d in range(7)]

            first_sub = max(0, 5 - j)
            up = S.upper(29, r, first_sub, b)
            padded = list(up) + [0] * (7 - len(up))
            assert len(padded) == 7
            if b:
                true_cases += 1
                x = S.ceildiv(r * (r - 1) * (r - 2) * S.SCALE, S.B ** 3)
                expected = [0, x if first_sub == 0 else 0, x * max(0, 2 - first_sub), 0, 0, 0, 0]
                assert padded == expected
            else:
                false_cases += 1
                assert r in RATES20
                f_eff = min(first_sub, 2)
                queried_rf.add((r, f_eff))
                expected = [targets_420[(r, 7 * f_eff + z)] for z in range(7)]
                assert padded == expected

            # Exact 7-lane match against (Recorded.price e j b).front d = Raw.read front_{f_idx} 225 d
            assert padded == lean_lanes
            w = sum(v << (225 * d) for d, v in enumerate(padded))
            assert w == lean_w
            if w not in seen_fronts:
                assert len(seen_front_words) == f_idx
                seen_front_words.append(w)
                seen_fronts[w] = (b, r, first_sub if b else min(first_sub, 2))
                if b:
                    true_fronts += 1
                else:
                    false_fronts += 1

    assert seen_front_words == lean_fronts
    assert true_cases == 288 and false_cases == 324 and true_cases + false_cases == 612
    assert len(seen_fronts) == 59 and false_fronts == 38 and true_fronts == 21
    assert len(queried_rf) == 38

    counts_266 = Counter(
        len(splits_420[(r, 7 * f + z)])
        for r, f in sorted(queried_rf)
        for z in range(7)
    )
    total_266 = sum(k * v for k, v in counts_266.items())
    assert sorted(counts_266.items()) == [(1, 64), (2, 153), (3, 47), (4, 2)]
    assert total_266 == 519

    payload_796_len = 420 + 28 * total_420
    payload_519_len = 266 + 28 * total_266
    assert payload_796_len == 22708 and payload_519_len == 14798

    print(
        f"pw0_max_bits={max_pw0_bits} menus={len(menu_rows)} col_weights={col_weights} "
        f"splits420={total_420} splits266={total_266} cases={true_cases}+{false_cases} "
        f"fronts={false_fronts}+{true_fronts}"
    )


if __name__ == "__main__":
    main()
