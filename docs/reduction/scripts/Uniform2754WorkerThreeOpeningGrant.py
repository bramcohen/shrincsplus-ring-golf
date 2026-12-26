"""Check the local equalities of WorkerThreeOpeningGrant on finite structural inputs.

Synthetic columns only. No signing runs, digest oracle, or numerical tables.
Run with Python 3.11+ and assertions enabled.
"""

from itertools import product

MOD = 2049
CAP = (7,) * 4 + (6,) * 4 + (8,) * 24 + (7,) * 12 + (11, 35)
RADICES = (255, 255) + (1445,) * 6 + (2025,) * 3 + (255,)


def unpack(rank):
    parts = []
    for r in RADICES:
        rank, i = divmod(rank, r)
        parts.append(i)
    assert rank == 0
    return tuple(parts)


def ranks():
    p = 255**6
    assert 1445**6 * 2025**3 == p * p
    count = 0
    for pos, radix in enumerate(RADICES):
        for i in range(radix):
            for high in (False, True):
                parts = [d - 1 if high else 0 for d in RADICES]
                parts[pos] = i
                s = 0
                for d, j in zip(RADICES[2:-1][::-1], parts[2:-1][::-1]):
                    s = s * d + j
                z, w = divmod(s, p)
                a, b, *_, c = parts
                # Assemble in the five fields of DrawPLayout.ranks.
                rank = a + 255 * (b + 255 * (w + p * (z + p * c)))
                assert 0 <= rank < 255**15 and unpack(rank) == tuple(parts)
                count += 1
    return count


def child(i, b):
    return (2 * i + b) % MOD


def sites():
    count = 0
    for n in (16, 32, 64):
        for j in range(46):
            width = min(n << (j + 1), MOD)
            seen = set()
            for parent in range(min(n << j, MOD)):
                pair = tuple(child(parent, b) for b in (0, 1))
                assert pair[0] != pair[1]
                for b in (0, 1):
                    assert ((2 * parent + b) ^ 1) % MOD == pair[1 - b]
                seen.update(pair)
                count += 1
            assert seen == set(range(width))
    return count


def join_steps():
    """Both witnesses can be independent, both present, or both absent."""
    count = 0
    for j in range(45):
        for bits in product((False, True), repeat=4):
            left_visit, left_send, right_visit, right_send = bits
            joined = (left_visit or left_send) and (right_visit or right_send)
            # -1 is the empty column. Include every possible primitive maximum.
            for direct in range(-1, CAP[j] + 1):
                levels = set(range(direct + 1))
                supplied = {b for b, flag in enumerate(bits) if flag}
                if supplied & {0, 1} and supplied & {2, 3}:
                    levels.update(range(CAP[j] + 1))
                for e in range(CAP[j] + 1):
                    assert (e in levels) == (joined or direct >= e)
                    count += 1
    return count


def terminal():
    words = [(a, b, 22 - a - b) for a in range(12) for b in range(14) if a + b <= 22]
    count = 0
    overlap = 0
    # Compare one contributor to one requested site. An active contribution
    # and a mate contribution refer to distinct sites at that row.
    for (a, b, c), (x, y, z) in product(words, repeat=2):
        for active, mate in ((False, False), (True, False), (False, True)):
            cut = max(13 + c if active else -1, b if mate else -1)
            assert (cut >= y) == (active or (mate and y <= b))
            assert (cut >= 13 + z) == (
                (active and z <= c) or (mate and b == 13 and z == 0)
            )
            overlap += int(mate and b == 13 and z == 0)
            # At row 44, an active mid alone supplies both children.
            for l, r in product((False, True), repeat=2):
                guard_r = active or (mate and x <= a)
                via_children = (active or l) and (active or r)
                high = 11 if active or (l and r) else (a if mate else -1)
                assert (high >= x) == (guard_r or via_children)
                count += 1
    assert overlap > 0
    return len(words), count, overlap


def projected(mark):
    j, i, e = mark
    if j == 0 and e:
        return i // 2, "half", i % 2, e - 1
    if j == 1:
        return i // 4, "quarter", i // 2 % 2, i % 2, e
    return None


def owner_rows():
    count = 0
    for n in (16, 32, 64):
        coords = set()
        for o, side in product(range(n), (0, 1)):
            half = 2 * o + side
            assert projected((0, half, 0)) is None
            for e in range(1, 8):
                here = projected((0, half, e))
                assert here == (o, "half", side, e - 1)
                coords.add(here)
                if e < 7:
                    assert projected((0, half, e + 1)) == (o, "half", side, e)
                else:
                    for b in (0, 1):
                        assert projected((1, child(half, b), 0)) == (
                            o,
                            "quarter",
                            side,
                            b,
                            0,
                        )
            for b, e in product((0, 1), range(8)):
                here = projected((1, child(half, b), e))
                assert here == (o, "quarter", side, b, e)
                coords.add(here)
        assert len(coords) == n * (2 * 7 + 4 * 8)
        count += len(coords)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    print("ranks", ranks(), "parent sites", sites(), "join cuts", join_steps())
    print(
        "guard words, cases, overlaps", *terminal(), "local coordinates", owner_rows()
    )
