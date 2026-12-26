"""Direct checks of the two named sites and the repeat payment at a block boundary."""
from itertools import product


def step(x, u):
    return (2 * x + u) % 2049


def alternates(b):
    # With the previous center at zero the new center is b.
    # Solve for the two other parents of the sibling's two children.
    sibling = 1 - b
    sites = {x for x in range(2049) if x != sibling
             if any(step(x, u) == step(sibling, v) for u, v in product(range(2), repeat=2))}
    offsets = sorted(((x - b) % 2049 for x in sites), key=lambda x: min(x, 2049 - x))
    assert offsets == ([1023, 1024] if b else [1026, 1025])
    return offsets


def paths(previous, cold, hot):
    cases = 0
    for target, turns in product(range(16), repeat=2):
        c, h, z = cold, hot, 0
        # Both owners range separately over the same list of 16 turn words.
        for day in range(4):
            t, u = target >> day & 1, turns >> day & 1
            sibling = step(z, 1 - t)
            if day:
                assert (h - z) % 2049 not in (1024, 1025)
            if day or t != previous:
                assert h == z or sibling not in (step(h, 0), step(h, 1))
            assert sibling not in (step(c, 0), step(c, 1))
            ch, hh, zz = step(c, u), step(h, u), step(z, t)
            assert ch != zz
            if day:
                assert (hh == zz) == (h == z and u == t)
            else:
                for passed in (False, True):
                    hit = hh == sibling or (passed and step(h, 1 - u) == sibling)
                    assert hit == (t == previous and (u == previous or passed))
                assert (hh == zz) == (t != previous and 1 - u == t)
                if t != previous or u == previous:
                    assert (hh - zz) % 2049 in (0, 1, 2048)
            # Neither owner supplies an alternate at the following date.
            for x in (hh, ch):
                assert x == sibling or all(step(x, v) != step(sibling, w)
                                            for v, w in product(range(2), repeat=2))
            c, h, z = ch, hh, zz
            cases += 1
    return cases


def split(previous, hot):
    cases = 0
    # Unit 1/16. The ordered choices belong to the remaining q-2 owners.
    for q in range(2, 30):
        for other_hit in (False, True):
            for count_c in range(q - 1):
                for count_h in range(q - 1 - count_c):
                    pairs = count_c * count_h
                    total = 0
                    for u in range(2):
                        visit = step(hot, u) == 1 - previous
                        direct = other_hit or visit
                        payment = 16 * direct + 17 * pairs
                        assert payment >= 16 * (direct or bool(pairs))
                        total += payment
                    assert total == 16 + 16 * other_hit + 34 * pairs
                    cases += 1
    return cases


def misses():
    cases = 0
    for s in range(16):
        count = 0
        for word in range(8):
            first = next((1 << d for d in range(1, 4) if word >> (d - 1) & 1), 0)
            for draw in range(1024):
                hits = first | int(draw == 0)
                count += not (s & hits)
        avoid = 8 - 4 * bool(s & 2) - 2 * bool(s & 4) - bool(s & 8)
        assert count == (1024 - (s & 1)) * avoid
        cases += 8192
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    geometry = payments = 0
    for bit in (0, 1):
        c, h = alternates(bit)
        geometry += paths(bit, c, h)
        payments += split(bit, h)
    print("path steps", geometry, "repeat payments", payments, "abstract misses", misses())
