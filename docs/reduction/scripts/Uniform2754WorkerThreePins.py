"""Check the first-pin cutoff, endpoint reuse and conditional right-edge law."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeHistory import P, step, upper


def alias(y):
    d = min(y, 1024 - y)
    return 0 if d >= 512 else 1024 >> (1 + d.bit_length())


def first_pin():
    cases = 0
    for k, j, i in product(range(3), range(1, 28), range(11)):
        h = 4 + k + j + 1 + i
        if h >= 11:
            assert 2048 * upper(h) <= 1 << h
            continue
        for parent in range(1 << (4 + k + j)):
            for turn in (0, 1):
                sibling = step(parent, 1 - turn)
                for x in range((1 << i) + 1):
                    offset = 1024 + x if turn else (1 << i) - 1 - 1024 - x
                    marker = ((sibling << i) + offset) % P
                    assert marker >= 1 << h
                    cases += 1
    print("early positions", cases)


def repeated():
    verified = hits = 0
    maximum = [0] * 1025
    for i, side in product(range(10), (0, 1)):
        length = 10 - i
        half = 1 << (length - 1)
        origin = 1024 + (side << i)
        for y in range(1025):
            bits = (1024 + y - (origin << length)) % P
            possible = bits < 2 * half
            assert possible == ((y if side else 1024 - y) < half)
            if possible:
                assert bits // half == side
                if max(0, 2 * y - 1) < 1024:
                    assert side == 1
                maximum[y] = max(maximum[y], 1024 >> length)
                hits += 1
            verified += 1
    assert maximum == [alias(y) for y in range(1025)]
    print("reuse", verified, "possible", hits)


def right_edge():
    tests = 0
    for i, repeated_owner in product(range(9), (False, True)):
        counts = Counter()
        for v in range(1 << i):
            for target_bit in (0, 1):
                for turn in ((1,) if repeated_owner else (0, 1)):
                    position = 1024 - v
                    at = step(position, turn)
                    sent = step(position, 1 - turn)
                    sibling = 1 - target_bit
                    flags = (at == sibling, sent == sibling, at == target_bit)
                    assert sum(flags) <= 1
                    assert flags == (v == 0 and target_bit == 1 and turn == 1,
                                     v == 0 and target_bit == 1 and turn == 0,
                                     v == 0 and target_bit == 0 and turn == 1)
                    counts.update(label for label, yes in zip("VSE", flags) if yes)
                    tests += 1
        assert [counts[key] for key in "VSE"] == [1, int(not repeated_owner), 1]
    print("right-edge outcomes", tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the pin checks")
    first_pin()
    repeated()
    right_edge()
