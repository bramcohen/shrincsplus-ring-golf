"""Check counter arithmetic against the published load-six certificate."""

import re

from CounterFees import src, words
from CounterPanel import caps, seed


def source(name):
    return (
        src / f"Uniform2754ChainRadiusProofJointShiftLightSix{name}.lean"
    ).read_text()


def packed(name):
    return [int(x, 16) for x in re.findall(r"readCount (0x[0-9a-f]+)", source(name))]


def check():
    grid = 10**6 * 2**320
    prices = {
        (int(r), int(f), int(c), int(s)): int(z) * grid // 10**36
        for r, f, c, s, z in re.findall(
            r"\| (\d+),(\d+),(\d+),(\d+) => (\d+) \* gridUnit / 10\^36",
            source("Ceilings"),
        )
    }
    paid = {
        (int(k), int(e), int(l), int(h == "true")): int(z) << int(t)
        for k, e, l, h, z, t in re.findall(
            r"\| (\d+),(\d+),(\d+),(false|true) => (\d+) <<< (\d+)", source("Paid")
        )
    }
    computed = caps(6, prices)
    assert len(computed) == 70
    for key, v in computed.items():
        assert v <= paid.get(key, 0), key
    (initial,) = packed("Seed")
    assert seed(6, paid) == initial
    shared = packed("Share")
    expected = {16: packed("Rec16A"), 32: shared[:6], 64: shared[6:12]}
    for u, rows in expected.items():
        assert words(u, 6, initial) == [initial] + rows, u
    print("Verified 70 cap inequalities, the packed seed and 18 counter words.")


if __name__ == "__main__":
    check()
