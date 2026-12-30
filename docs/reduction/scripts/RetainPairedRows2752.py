"""Distribute a verified wide rank row to the two ordinary output flags."""
from collections import defaultdict
from functools import cache
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from RetainRankSeries2752 import ordinary


@cache
def paired(q, book, k, e, l, inc):
    assert e + l >= 6
    terms = ordinary(q, book, k, e, l, inc, 1)
    off = [(s, t, v) for h, s, t, v in terms if h == 0]
    on = [(s, t, v) for h, s, t, v in terms if h == 1]
    assert off == on and len(terms) == len(off) + len(on)
    return off


def expand(q, book, factors, x, tx, group):
    split = defaultdict(int)
    shared = defaultdict(int)
    for (k, rem, tag, e, l, inc, seen), amount in group.items():
        c = k + e + l
        if seen and e + l >= 6:
            weights = paired(q, book, k, e, l, inc)
            if weights:
                mass = amount * factors[k][e + l]
                for s, t, v in weights:
                    shared[s, c - s, rem, t, tag] += mass * v
        else:
            weights = ordinary(q, book, k, e, l, inc, seen)
            if weights:
                mass = amount * factors[k][e + l]
                for h, s, t, v in weights:
                    split[h, s, c - s, x, rem, t, tx, tag] += mass * v
    for (s, rest, rem, t, tag), value in shared.items():
        split[0, s, rest, x, rem, t, tx, tag] += value
        split[1, s, rest, x, rem, t, tx, tag] += value
    return split
