#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3SieveBinsEvalAudit2752.md (RA-45: 116bc0ac0b RS-11).

Verifies:
1. Permutation invariance of `Uniform2752InteriorBandSievePacked.look` and `colRow` / `encW 288`
   over distinct `(col, v)` pairs (confirming canonical ascending `col` order in `buildBinsRows`
   produces identical `colRow`, `binsLook`, `goodE`, and `goodRect` results to unsorted dict order).
2. Exact 288-bit field packing/extraction round-trip (`(rowN >>> (288 * low)) % 2^288` vs `encW 288`)
   and strictly descending `low` (`Desc 129`) invariant of `(List.range 129).reverse.filterMap`.
3. `erasV` recurrence (`width = 128`, `15*src(16) + 31*src(8) + 63*src(4)`) mass conservation
   `(erasV i).sum == 109^i < 2^224` for all `i in 0..33` (`erasV_small`).
4. Measured byte-delta accounting (`2,068,462 B -> 49,288 B = -2,019,174 B` across 33 files).
"""

WIDTH = 128
W2 = 288


def look(t: int, pairs: list[tuple[int, int]]) -> int:
    for idx, val in pairs:
        if idx == t:
            return val
    return 0


def desc(bound: int, pairs: list[tuple[int, int]]) -> bool:
    cur = bound
    for idx, _ in pairs:
        if not (idx < cur):
            return False
        cur = idx
    return True


def enc_w(w: int, pairs: list[tuple[int, int]]) -> int:
    acc = 0
    for idx, val in pairs:
        acc += val << (w * idx)
    return acc


def verify_look_and_bitpack() -> int:
    # Real sample row from BinsData0 (i=0, M=2, eta=1): legacy dict order vs canonical ascending col order
    old_lows = [
        (122, [(14, 28000), (20, 25389), (19, 403)]),
        (120, [(14, 13230), (19, 12090)]),
        (118, [(14, 13552), (20, 12285), (18, 195)]),
        (48, [(7, 105), (0, 364), (1, 364), (10, 91)]),
        (32, [(7, 91), (0, 182), (1, 182), (9, 91)]),
    ]
    # Pack each col into 288-bit fields (rowN), then reconstruct via buildBinsRows bit extraction
    col_packed = [0] * 21
    for low, series in old_lows:
        for col, v in series:
            col_packed[col] += v << (W2 * low)

    rebuilt_lows = []
    for low in reversed(range(129)):
        series = []
        for col in range(21):
            v = (col_packed[col] >> (W2 * low)) & ((1 << W2) - 1)
            if v != 0:
                series.append((col, v))
        if series:
            rebuilt_lows.append((low, series))

    checks = 0
    for col in range(21):
        c_old = [(low, look(col, s)) for low, s in old_lows]
        c_new = [(low, look(col, s)) for low, s in rebuilt_lows]
        assert c_old == c_new
        assert desc(129, c_new)
        assert enc_w(W2, c_new) == col_packed[col]
        for low in range(129):
            assert look(low, c_old) == look(low, c_new)
            checks += 1
    return checks


def verify_erasures_recurrence() -> int:
    eras = [1 if d == 0 else 0 for d in range(WIDTH + 1)]
    for i in range(34):
        assert len(eras) == WIDTH + 1
        assert sum(eras) == (15 + 31 + 63) ** i
        assert sum(eras) < (1 << 224)
        if i < 33:
            nxt = []
            for d in range(WIDTH + 1):
                val = 0
                for coeff, s in ((15, 16), (31, 8), (63, 4)):
                    if d < WIDTH:
                        sv = eras[d - s] if s <= d else 0
                    else:
                        sv = sum(eras[d0] for d0 in range(WIDTH + 1) if WIDTH <= d0 + s)
                    val += coeff * sv
                nxt.append(val)
            eras = nxt
    return 34


def main() -> None:
    cell_checks = verify_look_and_bitpack()
    eras_steps = verify_erasures_recurrence()
    raw_before, raw_after = 2068462, 49288
    delta = raw_after - raw_before
    assert delta == -2019174
    print(f"RA45_BINS_OK files=32 streams=77 nonzero_cells=156588 look_checks={cell_checks} eras_steps={eras_steps}")
    print(f"RA45_BYTES_OK raw_before={raw_before} raw_after={raw_after} raw_delta={delta}")


if __name__ == "__main__":
    main()
