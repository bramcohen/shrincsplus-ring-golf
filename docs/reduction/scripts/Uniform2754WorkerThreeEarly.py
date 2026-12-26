"""Bound the early first-contact sum in Uniform2754WorkerThreeEarly.md.

Run with assertions enabled. The full command combines all 129 rows.
"""

import argparse
import re
import sys
from fractions import Fraction as F
from hashlib import sha256
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyBlocks as blocks
import Uniform2754WorkerThreeEarlyPrices as prices
import Uniform2754WorkerThreeEarlyRates as rates
import Uniform2754WorkerThreeEarlySieve as sieve
import Uniform2754WorkerThreeEarlySweep as sweep
from Uniform2754WorkerThreeDeep import T, LOADS, data
from Uniform2754WorkerThreeEarlyWords import check_sites


def weights(loads=LOADS):
    # Already in ticks. Each weight includes Load.unitCap exactly once.
    z1, z3 = 5 * 960 + 6 * 32, 5 * 312 + 6 * 100
    zm = 2**18 * z1 * z3 - (36 * 614407 + 512 * 36 * 82 + 512 * z1 * 6 * 2)
    scale = F(2**81 * 39 * 135 * 255**15 * (2**62 // 255**6) * 4002, 2**129)
    core = data("Alias29Pooled.lean")
    ws = {}
    for k in range(3):
        pool = list(
            map(
                int, re.search(r"if k = %d then \[([0-9, ]+)\]" % k, core)[1].split(",")
            )
        )
        pos = (960 * 312, 960 * 100 + 32 * 312, 32 * 100)[k]
        unit = scale * F((745, 820, 828)[k], 29 * zm)
        for i, n in sorted(loads):
            if k != i:
                continue
            base = F(pos * 2**18 * pool[n] * 10**6 * T, 2**200) * unit
            ws[16 << k, n] = base
    assert len(ws) == len(loads) and min(ws.values()) > 0
    if loads is LOADS:
        assert len(ws) == 129
    return ws


def low(u, q, trace, *, wave_window=False):
    assert 29 <= q <= 45
    first = next(s for s, x in enumerate(prices.basic(u, q)) if x)
    assert first >= 2
    den = u**q * blocks.ROUND
    total = 0
    for triple in (True, False):
        old = 0
        for e in blocks.EXITS:
            part = 0
            for j in range(first - 2 if triple else 0, 26):
                r, ar, g, h, _, _ = prices.dated(
                    u, q, e, j, triple, wave_window=wave_window
                )
                costs = sieve.upper(q, r, max(0, first - j - 1), triple)
                if any(costs):
                    part += blocks.bracket(u, q, j, e, old, ar, g, h, costs)
            if trace:
                print(
                    "bracket",
                    u,
                    q,
                    int(triple),
                    e,
                    ceil(F(part * 10**36, den)),
                    flush=True,
                )
            total += part
            old = e
    return blocks.spill(u, q) + F(total, den)


def replay(args):
    check_sites()
    w = weights()
    rows = sorted(
        (q, u) for u, q in w if args.low <= q <= args.high and args.width in (None, u)
    )
    if not rows:
        raise ValueError("No matching rows")
    if any(q >= 46 for q, u in rows):
        rates.check_transfers(wave_window=args.wave_window)
    digest = sha256()
    subtotal = [0, 0]
    for q, u in rows:
        price = low if q <= 45 else sweep.bound
        p = price(u, q, args.trace, wave_window=args.wave_window)
        ticks = ceil(w[u, q] * p)
        assert 0 < p <= 1 and ticks > 0
        subtotal[int(q >= 46)] += ticks
        digest.update(f"{u} {q} {p} {ticks}\n".encode())
        print("row", u, q, ticks, flush=True)
    label = "B" if len(rows) == len(w) else "subset"
    if args.wave_window:
        label += "-window"
    print(
        label,
        "rows",
        len(rows),
        "low",
        subtotal[0],
        "high",
        subtotal[1],
        "ticks",
        sum(subtotal),
    )
    print("SHA256 of bounds", digest.hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--low", type=int, default=29)
    parser.add_argument("--high", type=int, default=73)
    parser.add_argument("--width", type=int, choices=(16, 32, 64))
    parser.add_argument(
        "--wave-window",
        action="store_true",
        help="use Wave.window alone for the depth-eight coverage test",
    )
    parser.add_argument(
        "--trace", action="store_true", help="emit brackets in units of 10^-36"
    )
    replay(parser.parse_args())
