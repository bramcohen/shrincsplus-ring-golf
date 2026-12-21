"""Compute integer rank prices by inclusion-exclusion for the Lean cache."""

import argparse
from functools import reduce
from operator import or_

from d1_rank_cache import ALPHABETS, SRC, cache_module, entries, patterns


def price(b, costs, masks, fail):
    n = ALPHABETS[b][1]
    required = reduce(or_, masks, 0)
    count = 0
    for d in range(16):
        if d & required != d or d & fail:
            continue
        ms = sorted(x & (d | fail) for x in masks if x & (d | fail))
        key = sum(m << (4*i) for i, m in enumerate(ms))
        count += (-1)**d.bit_count() * n**(len(masks)-len(ms)) * costs[key]
    den = n**(len(masks)+1)
    return ((max(0, count) << 48) + den - 1)//den


def quotes(b):
    costs = {int(s[:8], 16): int(s[8:], 16) for s in entries(b)}
    fields = []
    for masks in set(patterns(b)):
        if not 0 < len(masks) <= 7:
            continue
        for fail in (0, 1, 2, 4, 8):
            if fail and max(masks) >= 2*fail:
                continue
            key = fail + sum(m << (4*i+4) for i, m in enumerate(masks))
            value = price(b, costs, masks, fail)
            assert key < 2**32 and value < 2**96
            fields.append(f"{key:08x}{value:024x}")
    return sorted(fields)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the Lean sources")
    args = parser.parse_args()
    for b in range(3):
        path = SRC / f"Uniform2754IncompleteD1RankPriceData{b}.lean"
        source = cache_module(b, quotes(b), "KeySum", "d1_rank_prices.py",
                              "numericQuote", "amount", 8)
        if not path.exists() or path.read_text() != source:
            if not args.write:
                raise SystemExit(f"out of date {path.name}")
            path.write_text(source)
