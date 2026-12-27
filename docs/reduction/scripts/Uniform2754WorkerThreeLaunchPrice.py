"""Check the first-launch arithmetic and a finite model of projection.

Python 3.11+, assertions enabled. No signing image or oracle inputs.
"""

from fractions import Fraction as F
from itertools import permutations, product


def prices():
    f = F(1, 1 << 128)
    beta = 1 + F(1, 1 << 80)
    limit = 1 << 40
    launches = 26
    risk = max(81920, 77824, 119808)
    startup = 34 * 13 + 5 + 412 * (41 + 21 * 42) + 1
    paid = 2 * 512 * 21 * 53 + 992 * 22 * 42
    floor = startup + paid + min(780143, 793974, 807293)
    deposit = launches * risk
    assert startup == 380724 and floor == 3217187
    assert deposit == 3115008 and deposit + 1 <= floor
    m = F(((1 << 64) + 130) // 131, 1 << 185)
    gamma = m / (1 - 24 * m)
    raised = gamma * (1 + F(1, 1 << 60))
    c = (F(256, 131) + F(1, 1 << 51)) * f
    assert gamma * (1 + risk * f) <= raised <= f and raised + m <= c
    bad = risk * f * launches * limit * F(1, 1 << 160)
    loss = bad + F(1, 1 << 1500)
    assert bad < F(1, 1 << 226) and beta * loss < F(1, 1 << 225)
    assert f + beta * loss < 2 * f <= F(2, 1 << 127)
    print(
        "startup, other HT chains, floor, deposit, spare",
        startup,
        paid,
        floor,
        deposit,
        floor - deposit - 1,
    )
    print("extra fixed loss after bias below 2^-225")


# Three places. A draw at each place is one of two dirty returns (0,1),
# two active returns (2,3), or a failed launch (4). A preceding test on
# an indicated place hits at 3. Usability depends on ALL the coordinates.
def run(values, order, tests, offset):
    usable = (sum(values) + offset) % 5 != 0
    hit = next((p for p in order if p in tests and values[p] == 3), None)
    signs = 0
    markers = []
    index = 0
    while index < len(order):
        signs += 1
        for p in order[index : index + 2]:
            index += 1
            markers.append(p)
            if values[p] < 2:
                target = p if usable and hit is None else None
                return usable, hit, signs, markers, target
            if values[p] < 4:
                break
        else:
            break
    return usable, hit, signs, markers, None


def projection():
    draws = list(product(range(5), repeat=3))
    total = needed = projected = reached = lost = unusable = 0
    for order, mask, offset in product(permutations(range(3)), range(8), range(5)):
        tests = {p for p in order if mask >> p & 1}
        results = {v: run(v, order, tests, offset) for v in draws}
        # Existentially extend a witness along its target coordinate.
        fibers = {
            (v[:p] + v[p + 1 :], p)
            for v, (_, _, _, _, p) in results.items()
            if p is not None
        }
        count = hit_cost = 0
        for v, (ok, hit, signs, markers, target) in results.items():
            total += 1
            L = {p for p in order if (v[:p] + v[p + 1 :], p) in fibers}
            assert L <= set(markers) and len(L) <= 2 * signs
            count += len(L)
            if target is not None:
                assert target in L and v[target] < 2
                hit_cost += 1
            if not ok:
                unusable += len(L)
            elif hit is None:
                reached += len(L)
            else:
                # The modeled service can stop on the very first hit.
                assert L <= {hit}
                lost += len(L)
        assert count == 5 * len(fibers) and 5 * hit_cost <= 2 * count
        needed += hit_cost
        projected += count
    assert projected == reached + lost + unusable and min(reached, lost, unusable) > 0
    print("outcomes, witnesses, projected pairs", total, needed, projected)
    print("reached, middle, unusable", reached, lost, unusable)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    prices()
    projection()
