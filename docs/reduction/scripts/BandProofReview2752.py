"""Local checks for the BandProof referee report. No input data required."""

from fractions import Fraction
from math import ceil


def basic_counts():
    # At owner width 16 exclude owner 2. Both 0 and 2049 map to site 0.
    n = 2**8
    hits = [i for i in range(16*n) if i//n != 2 and i % 2049 == 0]
    assert hits == [0, 2049]
    assert len(hits) > ceil(Fraction(n, 2049))
    assert len(hits) == ceil(Fraction(16*n, 2049)) - n//2049
    print("date 8, width 16, residue 0", hits)


def changes():
    # Distinct local keys are generated only at their target block.
    cases = 0
    hidden = []
    for j in range(1, 28):
        for length in (2, 6):
            pending = set()
            seen = set()
            for b in reversed(range(11)):
                local = {d+i for d in range(1, length+1)
                         if (j+d)//4 == b for i in (0, 6)}
                assert local.isdisjoint(pending)
                seen.update(local)
                if b == j//4:
                    hidden.extend((j, length, i) for i in sorted(local))
                    pending.clear()
                else:
                    pending.update(local)
                if b < j//4:
                    assert not pending
            assert not pending and len(seen) == 2*length
            cases += 1
    # j=1, release the next slot at date 2. No carried key appears.
    assert (1, 2, 1) in hidden
    print("date/length cases", cases, "same-block keys before support filter", len(hidden))


def marks():
    # Core.cell and tailCell set the mark for lo=0 even with no exit.
    for b in (9, 10):
        lo = exits = 0
        tag = lo == 0 or lo < exits
        mark = b < 9 and tag
        assert tag and not mark
    # The zero-centre, zero-arrival row with no forced day and no
    # required bit has only mask 0 and positive unit slot product.
    assert 0 < (2**88)**4
    print("last blocks, no previous band", "matrix tag", int(tag), "program mark", int(mark))


def excess():
    # Eleven steps on a 2049-cycle reach 2048 sites with positive mass,
    # but the excess is zero beyond ten steps.
    d = 11
    assert pow(2, d, 2049) == 2048
    assert Fraction(1, 2**d) > 0 and max(0, 2**max(0, 11-d)-1) == 0
    print("lag 11, reachable site", Fraction(1, 2**d), "excess 0")


if __name__ == "__main__":
    basic_counts()
    changes()
    marks()
    excess()
