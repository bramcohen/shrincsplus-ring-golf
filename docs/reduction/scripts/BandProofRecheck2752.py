"""Finite checks of the 2752 band proof supplement, without table evaluation."""
from math import factorial, lcm


def scales():
    mass = factorial(14) << 416
    den = 4096*lcm(*range(1, 15))*32**14
    assert den == 1742594033425311077588470333440
    assert mass == 3963617280*den*2**320
    n = 0
    for before, k in ((28, 29), (18, 7), (12, 4)):
        for c in range(before+1):
            for r in range(2):
                for m in range(15-r):
                    if c < k and m < 5:
                        continue
                    divisor = 16**(c+m+r+max(0, c-k))
                    divisor *= (4096*32)**m * factorial(m)
                    assert mass % divisor == 0
                    n += 1
    print(n, "tail scale divisions exact")


def flags():
    n = 0
    for b in range(11):
        for f in range(8):
            for req in (0, 1, 2, 4, 8):
                for free in (0, 1, 2, 4, 8):
                    if free & req:
                        continue
                    for mask in range(16):
                        if mask & req != req:
                            continue
                        side = int(b < 9 and mask != req)
                        dest = (2*f+side) % 8
                        assert (dest & 1) == side
                        if b < 9 and mask == req:
                            assert mask & ~free == req
                        if b < 9 and free and mask == req | free:
                            assert side == 1 and mask & ~free == req
                        for prev in (0, 1):
                            lo = 0 if not prev else (28 if b >= 9 else prev)
                            for exits in (0, 1, 2, 28):
                                tag = int(lo == 0 or exits > lo)
                                if b >= 9:
                                    assert side == 0 and tag == 1-prev
                        n += 1
    print(n, "mask and flag cases")


def deductions():
    # The physical first-marker witness needs one label beyond the
    # disjoint union of the center and earlier-marker exclusions.
    n = 0
    for q in range(4, 29):
        for c in range(q+1):
            for e in range(q+3):
                survivors = max(c-e, 0)
                for size in range(1, q+1):
                    # Dates are sorted. Test feasibility by allocating
                    # early markers outside C, then late ones outside S.
                    outside = (1 << (q-c)) - 1
                    later = (1 << (q-survivors)) - 1
                    for early in range(size+1):
                        taken = (1 << early) - 1
                        available = taken & outside == taken and (
                            later & ~taken).bit_count() >= size-early
                        cap = (early == 0 or c+early-1 < q) and (
                            early == size or survivors+size-1 < q)
                        assert available == cap
                        n += 1
    print(n, "first-marker capacity checks")


if __name__ == "__main__":
    scales()
    flags()
    deductions()
