"""Verify the one-test rule for the physical half-pair menus."""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def pair(i):
    k = isqrt(i)
    t = i - k * k
    return (k, t) if t < k else (t - k, k)


def cases():
    problems = set()
    for cap in (616, 274, 211):
        seen = [set(), set()]
        for t in range(1, cap + 1):
            for side, h in enumerate(pair(t - 1)):
                seen[side].add(h)
            for column in seen:
                n = len(column)
                assert column == set(range(n))
                problems.update((n, h) for h in column)
    assert problems == {(n, h) for n in range(1, 26) for h in range(n)}
    return sorted(problems)


def check():
    total = skipped = naive = 0
    for n, h in cases():
        examined = {pair(i) for i in range(n)}
        chosen = pair(h)
        # Give each distinct operand its index at that site. One negative
        # input per side covers every value absent from the whole column.
        columns = [set(z) for z in zip(*examined)]
        excluded = [c - {v} for c, v in zip(columns, chosen, strict=True)]
        for hidden in product((False, True), repeat=2):
            for q in product(*(sorted(c | {-1}) for c in columns)):
                total += 1
                eligible = [j for j in (0, 1) if hidden[j] and q[j] not in excluded[j]]
                missing = [j for j in (0, 1) if hidden[j] and q[j] == chosen[j]]
                if q not in examined or not missing:
                    continue
                skipped += 1
                assert eligible and eligible[0] in missing
                j = hidden.index(True)
                naive += q[j] != chosen[j]
    assert skipped and naive
    print(
        "prefix and choice pairs",
        len(cases()),
        "tests",
        total,
        "skipped matches",
        skipped,
        "first hidden misses",
        naive,
    )


def rates():
    f = F(1, 1 << 128)
    m = F(((1 << 64) + 130) // 131, 1 << 185)
    g = m / (1 - 24 * m)
    raised = (1 + F(1, 1 << 60)) * g
    c = (F(256, 131) + F(1, 1 << 51)) * f
    assert m / f <= F(128, 131) + F(1, 1 << 57)
    assert 24 * m < F(1, 1 << 123) and g / m <= 1 + F(1, 1 << 122)
    for fee, hit in [(m, m), (g, m), (raised, m), (0, 2 * m), (0, F(128070, 1 << 144))]:
        assert 0 <= fee <= f and 0 <= hit and fee + hit <= c
    print("five exact price checks including raised middle fee")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
    rates()
