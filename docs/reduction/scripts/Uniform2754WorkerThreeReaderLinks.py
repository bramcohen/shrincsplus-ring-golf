"""Exact price and order checks for WorkerThreeReaderLinks.

Python 3.11+, assertions enabled. Uses only synthetic two-symbol links.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product


def bounds():
    size = 1 << 128
    f = F(1, size)
    m = F(((1 << 64) + 130) // 131, 1 << 185)
    c = (F(256, 131) + F(1, 1 << 51)) * f
    modulus = size // 5
    k = (size * size + modulus - 1) // modulus
    assert 5 * modulus + 1 == size and k == 5 * size + 6
    end = {2: 4 * m, 3: F(k, size * size)}
    for r, h in end.items():
        assert h < 1 - (1 - c) ** r
        # The reserve inequality is affine in the unused weight w.
        for X, w in product((c, F(1)), (F(0), F(1))):
            assert f >= w * ((1 - X + f) - (1 - h) / (1 - c) ** (r - 1))
            assert f >= w * ((1 - X + f) - (1 - c))
    assert end[2] + 3 * end[3] < 20 * f
    assert (end[2] + 3 * end[3]) / 4 < 5 * f
    assert 5 * f * f + f * f + m**3 < 7 * f * f < 17 * f * f + F(4, 1 << 272)
    print("r=2 and r=3, both reserve endpoints, reverse coefficient below 5")


def classify(times):
    if times[0] < times[1] and (len(times) == 2 or times[1] < times[2]):
        return "ordered"
    if len(times) == 2 or times[2] < times[1]:
        return "last before penultimate"
    if times[1] < times[0] < times[2]:
        return "middle first and initial before last"
    assert times[1] < times[2] < times[0]
    return "middle first and initial after last"


def histories(r):
    # Two distinct request addresses at every stage. All possible links
    # to the next stage, including coincident answers. Terminal targets
    # are tested on the first read regardless of the incoming path count.
    nodes = tuple(product(range(r), range(2)))
    orders = Counter()
    runs = charged = multiple = 0
    for links in product(range(2), repeat=2 * (r - 1)):
        paths = []
        for start in range(2):
            path = [(0, start)]
            for stage in range(r - 1):
                path.append((stage + 1, links[2 * stage + path[-1][1]]))
            paths.append(path)
        for walk in permutations(nodes):
            runs += 1
            index = {v: i for i, v in enumerate(walk)}
            prior = set()
            triggered = set()
            balance = 0
            for v in walk:
                if v[0] < r - 1:
                    balance += 1
                else:
                    matches = [
                        path
                        for path in paths
                        if path[-1] == v
                        and all(t in prior for t in path[:-1])
                        and (r == 2 or index[path[0]] < index[path[1]])
                    ]
                    if matches:
                        charged += 1
                        multiple += len(matches) > 1
                        balance -= r - 1
                        triggered.add(v)
                assert balance >= 0
                prior.add(v)
            for path in paths:
                times = tuple(index[v] for v in path)
                relative = tuple(sorted(range(r), key=times.__getitem__))
                orders[relative] += 1
                case = classify(times)
                if case == "ordered":
                    assert path[-1] in triggered
    assert len(orders) == (2 if r == 2 else 6)
    assert len(set(orders.values())) == 1
    assert multiple > 0
    print(
        "length",
        r,
        "runs",
        runs,
        "orders",
        len(orders),
        "charges",
        charged,
        "multiple",
        multiple,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    bounds()
    histories(2)
    histories(3)
