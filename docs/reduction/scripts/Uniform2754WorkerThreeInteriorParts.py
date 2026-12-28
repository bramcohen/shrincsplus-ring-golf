"""Print and check separate whole-tick targets for the grouped interior sum.

With no arguments check the budget and the case count. With --load print
space-separated cases (width, load, triple, limit, date, numerator, ticks).
Redirect them into one or more files, then use --combine on the full set.
Lean must still justify each numerator independently of the files.
"""

import argparse
import sys
from fractions import Fraction
from hashlib import sha256
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeInteriorFold as fold

T = 2**20
CAP = 4271 * T // 2
PUBLISHED = 2_239_184_196
DIGEST = "e9f8708218d044dba57b065a4263a195980161bcdf5e917e38d292432d6d5b23"
WIDTHS = (16, 32, 64)
LOADS = range(4, 29)


def cases(u, q):
    # The first supported date is 7-k. A triple needs j+2 >= 7-k.
    first = (7, 6, 5)[WIDTHS.index(u)]
    for triple in (1, 0):
        for e in fold.limits_for(q):
            for j in range(first - 2 if triple else 1, 28):
                yield triple, e, j


def budget():
    assert 2_132_570_680 <= 2034 * T < PUBLISHED <= CAP
    assert 15335 + 20340 + 11440 == 14320 + 21355 + 11440 == 47115
    walk = Fraction(958_914_184_783 + 105_096_406_426, 10**9)
    assert walk <= 1432
    deep = Fraction(47115, 10) + Fraction(123 + 9199, 1000)
    paired = Fraction(5713 * 2_786_815_191, 4379 * 10**6)
    charge = paired + Fraction(5713, 4002) * deep
    assert charge <= 10375
    count = sum(1 for u in WIDTHS for q in LOADS for _ in cases(u, q))
    # Splitting off the spill and every case costs at most one tick per case.
    assert count == 21_114 and PUBLISHED + count <= CAP
    print("Room at 2034 for Interior", 2034 * T - 2_132_570_680)
    print("Excess at 2034 for InteriorFold", PUBLISHED - 2034 * T)
    print("Room at 2135.5 for InteriorFold", CAP - PUBLISHED)
    worst = PUBLISHED + count
    print("Cases", count, "worst split", worst, "room", CAP - worst)
    print("Walk room", 1432 - walk, "low charge", charge, "room", 10375 - charge)


def unit(u, q):
    return fold.J.weights()[u, q] / (u**q * 2**200)


def emit(u, q):
    price = unit(u, q)
    limits = fold.limits_for(q)
    previous = dict(zip(limits, (0,) + limits[:-1], strict=True))
    for triple, e, j in cases(u, q):
        rates = fold.P.rates(u, q, e, j, bool(triple), cover_price=fold.price)
        x = fold.value(u, q, j, bool(triple), e, previous[e], rates)
        print(u, q, triple, e, j, x, ceil(price * x), flush=True)


def combine(paths):
    rows = {}
    for path in paths:
        for i, line in enumerate(path.read_text().splitlines(), 1):
            u, q, triple, e, j, x, ticks = map(int, line.split())
            key = u, q, triple, e, j
            if key in rows or x < 0 or ticks < 0:
                raise ValueError(f"{path}:{i} duplicate case or negative amount")
            rows[key] = x, ticks

    expected = {(u, q, *key) for u in WIDTHS for q in LOADS for key in cases(u, q)}
    if expected != rows.keys():
        raise ValueError(f"{len(expected - rows.keys())} missing cases, "
                         f"{len(rows.keys() - expected)} unexpected cases")

    digest = sha256()
    total = split = 0
    for u in WIDTHS:
        case_sum = spill_sum = 0
        for q in LOADS:
            price = unit(u, q)
            spill = fold.J.weights()[u, q] * fold.W.spill(u, q)
            spill_sum += ceil(spill)
            tag = sha256()
            amount = rounded = 0
            for triple, e, j in cases(u, q):
                key = u, q, triple, e, j
                x, ticks = rows[key]
                # Check the two integer inequalities for this ceiling.
                a, b = x * price.numerator, price.denominator
                if not (ticks - 1) * b < a <= ticks * b:
                    raise ValueError(f"Incorrect ceiling for {key}")
                tag.update(f"{triple} {e} {j} {x}\n".encode())
                amount += x
                rounded += ticks
            old = ceil(spill + price * amount)
            assert old <= ceil(spill) + rounded
            digest.update(f"{u} {q} {old} {tag.hexdigest()}\n".encode())
            total += old
            case_sum += rounded
        subtotal = case_sum + spill_sum
        print("Width", u, "cases", case_sum, "spill", spill_sum, "ticks", subtotal)
        split += subtotal
    if total != PUBLISHED or digest.hexdigest() != DIGEST:
        raise ValueError("Case numerators differ from the published fold")
    assert len(rows) == 21_114
    assert total <= split <= total + len(rows) <= CAP
    print("Pairs", total, "digest", digest.hexdigest())
    print("Separate ceilings", split, "extra", split - total, "room", CAP - split)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--load", type=int, nargs="+", choices=LOADS)
    action.add_argument("--combine", type=Path, nargs="+")
    parser.add_argument("--width", type=int, choices=WIDTHS)
    args = parser.parse_args()
    if args.width and not args.load:
        parser.error("--width requires --load")
    if args.combine:
        combine(args.combine)
    elif args.load:
        widths = (args.width,) if args.width else WIDTHS
        for q in sorted(set(args.load)):
            for u in widths:
                emit(u, q)
    else:
        budget()
