"""Check the last onset day, one centered replacement and the first return of a pair."""
from collections import Counter
from itertools import product


def append(rows, law):
    out = Counter()
    for (bits, count), mass in rows.items():
        for (extra, here), weight in law.items():
            out[bits | extra, count + here] += mass * weight
    return out


def onset():
    # Physical bits 1, 2 and 4 are the direct hit and the two alternates.
    physical = {(0, 0): 3833, (1, 0): 2, (2, 0): 2, (4, 0): 2, (0, 1): 1}
    abstract = {(0, 0): 2045, (1, 0): 2, (0, 1): 1}
    left = right = {(0, 0): 1}
    unit = 1 << 24
    tests = 0
    for n in range(30):
        assert sum(left.values()) == 3840**n
        assert sum(right.values()) == 2048**n
        warm = n * (n - 1)
        for required, k in product((False, True), range(n + 1)):
            a = b = 0
            for (bits, here), mass in left.items():
                pair = bits & 6 == 6
                if (not required or bits & 1 or pair) and here + pair >= k:
                    a += mass
            for (hit, here), mass in right.items():
                if here >= k:
                    b += mass * (unit if hit or not required else 4 * warm)
                if required and here + 2 >= k:
                    b += mass * warm
            assert a * 2048**n * unit <= b * 3840**n, (n, required, k)
            tests += 1
        left = append(left, physical)
        right = append(right, abstract)
    return tests


def offsets(previous):
    return (1023, 1024) if previous else (1026, 1025)


def first_step():
    cases = 0
    for previous, target, turn, rank in product((0, 1), repeat=4):
        cold, hot = offsets(previous)
        sibling = 1 - target
        for bit in (0, 1):
            assert (2 * cold + bit) % 2049 not in (target, sibling)
        visit = (2 * hot + turn) % 2049
        send = (2 * hot + 1 - turn) % 2049
        hit = visit == sibling or (rank and send == sibling)
        centered_stay = 1 - turn == target
        assert not hit or not centered_stay or rank
        assert visit != target or centered_stay
        assert (visit == target) == (previous != target and centered_stay)
        assert bool(hit) == (previous == target and (not centered_stay or bool(rank)))
        cases += 1
    return cases


def distant():
    # At local date h, test the two alternate parents of the target children
    # and the extra alternate needed for Immediate on the preceding day.
    cases = exceptional = 0
    for previous in (0, 1):
        cold, hot = offsets(previous)
        for h in range(1, 10):
            size = 1 << h
            for turns in range(size):
                targets = (1024, 1025, offsets(turns & 1)[0])
                for delta in targets:
                    assert (turns + delta - size * hot) % 2049 >= size
                    if (turns + delta - size * cold) % 2049 < size:
                        assert h == 9 and turns >> 8 == previous
                        exceptional += 1
                    cases += 1
    return cases, exceptional


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    print("onset thresholds", onset())
    print("first step", first_step())
    print("distant tests and possible cold returns", *distant())
