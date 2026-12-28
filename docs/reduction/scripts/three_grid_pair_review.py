"""Finite side conditions for the translated labelled comparison, before rounding."""
from fractions import Fraction as Q
import importlib.util
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "aligned", Path(__file__).with_name("three_grid_aligned.py"))
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)


def first_sites(index, cut):
    width = 16 << index
    start = 7 - index
    for v in range(start, cut):
        rate = Q(A.U.H.cap(width << v) - (1 << v) // 2049, (width - 1) << v)
        assert rate <= Q(1, 1920)
        if v >= 7:
            assert max(rate, Q(1, 2048)) <= A.U.prim(v)
    # At distance 1023 the sign must come from the last target bit.
    for direction in (-1, 1):
        extreme = direction * ((width << (start - 1)) - 1)
        assert abs(extreme) == 1023 and (2 * extreme - 3 * direction) % 2049
    for v in range(start, cut):
        site = A.U.witness(v, True) / 26
        corrected = site * (2 if 17 - index <= v <= 16 else 1)
        assert Q(1, 1920) <= corrected
        for first, gap in ((1, 10), (start + 1, 9)):
            for h in range(gap, v - first + 1):
                assert Q(A.U.H.cap(1 << h), 1 << h) <= corrected


def widened(index, cut):
    # A tie of ceiling entries can still conceal a positive selected mass.
    for full, direct in ((7, 7), (7, 3), (7, 0)):
        def matrices(n):
            return ({d: {0: [(1, n)]} for d in range(0, cut, 4)},) * 2
        for result in A.widen(cut, index, matrices(full), matrices(direct)):
            for d in range(0, cut, 4):
                sites = set(range(d - 1, d + 4)) & set(range(17 - index, 17))
                # One selection per date in the positive sum.
                expected = full + (2**len(sites) - 1) * (full - direct + 1)
                assert result[d][0] == [(1, expected)]


def erasures(index, cut):
    idle = A.M.O.idle.idle_cap(cut) if not index and cut >= 16 else Q(1)
    assert Q(19, 20) <= idle <= 1
    sources = range(7 - index, cut - 10)
    for s in sources:
        assert s + 10 < cut and s + 2 <= cut - 9
        # The latest possible silent exit at this source pays at most
        # twice the old named-site price (argument is the turn).
        turn = s + 1
        if turn >= cut - 12:
            assert 0 < A.U.marker(turn + 28 - cut, False) <= 2
        for n in range(4, 15):
            for k in range(1, n + 1):
                nonsilent = max(m * (n - k - m) for m in range(n - k + 1))
                ratio = (Q(nonsilent, 128) + Q(n*n, 128*256)) / idle**2
                assert ratio < 1 - Q(1, 2**k)
    return len(sources)


def slots():
    for age, expected in ((8, [2, 2, 2, 2, 1]), (4, [0, 0, 0, 2, 2])):
        def units(gap):
            return 0 if gap < 9 else 2 if gap <= 10 else 1
        assert [max(units(h + v) for h in range(age, age + 4))
                for v in range(-1, 4)] == expected


if __name__ == "__main__":
    slots()
    for cut in range(12, 29, 4):
        counts = []
        for index in range(3):
            first_sites(index, cut)
            widened(index, cut)
            counts.append(erasures(index, cut))
        print(cut, *counts)
