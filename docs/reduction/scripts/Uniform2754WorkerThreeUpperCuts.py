"""Finite layout checks for the 2,752-byte upper chain argument. No hash queries."""

# CountScreen.layer with the four 2,752 targets.
# (plain length, regular width, number of short columns, target)
ROWS = [(12, 54, 0, 435), (13, 43, 0, 396), (12, 54, 0, 434), (13, 43, 1, 397)]
OFFSETS = {6: (0, 2, 3, 5, 1, 4, 0, 2, 4), 7: (0, 2, 4, 5, 1, 3, 0, 3, 6)}
DELAYS = (0, 0, 0, 0, 2, 2, 3, 3, 3)
MASK = 2**64 - 1


def schedule(m, i, j):
    delay = DELAYS[i]
    if j >= delay:
        return (OFFSETS[m][i] + j - delay) % m
    if delay == 3 and j == 0:
        return m + 2
    return m + (j - (delay - 2) + (i in (5, 7))) % 2


def cap(m, width, p, i):
    delay = DELAYS[i]
    if p < m:
        return delay + (p - OFFSETS[m][i]) % m + 1
    if not delay:
        return width
    if p == m + 2:
        return width if delay == 2 else 1
    return delay - 1 + (p - m + (i in (5, 7))) % 2


def pointers():
    table = bytearray()
    for plain, width, _, _ in ROWS[:2]:
        m = (plain + 1) // 2
        w = width - 1
        bank = [k % m for k in range(w + 5)]
        bank.extend(schedule(m, i, j) for i in range(4, 9) for j in range(w))
        for p in bank:
            assert 0 <= p < m + 3 and 9 * p < 256
            table.extend((0x3608 + 8 * (9 * p)).to_bytes(2, "little"))
    assert len(table) == 1160
    return table


def slots(plain):
    pairs = [(2 * p, 2 * p + 1) for p in range(6)]
    if plain == 13:
        pairs.append((12, None))
    pairs.extend((plain + 2 * r, plain + 2 * r + 1) for r in range(3))
    # No skip or overlap at the boundary of the odd row.
    assert [c for pair in pairs for c in pair if c is not None] == list(
        range(plain + 6)
    )
    return pairs


def check_selector(table, l):
    plain, width, _, _ = ROWS[l]
    m, w = (plain + 1) // 2, width - 1
    pairs = slots(plain)
    sources = [set() for _ in pairs]
    required = sum(16 << (5 * p) for p in range(len(pairs)))
    spread = sum(1 << (5 * p) for p in range(10))
    loads = 0
    for i, t in enumerate(DELAYS):
        row = (l % 2) * 323 + (OFFSETS[m][i] if i < 4 else w + 5 + (i - 4) * w)
        limits = [cap(m, width, p, i) for p in range(10)]
        adjusted = 10 * spread + sum(
            (16 - min(x, 15)) << (5 * p) for p, x in enumerate(limits)
        )
        for d in range(width):
            # The counter points one entry past the next halfword.
            base = 2 * row
            end = base + 2 * d
            visited = 0
            for st in range(w - d, w):
                end -= 2
                assert base <= end <= len(table) - 2
                ptr = int.from_bytes(table[end : end + 2], "little")
                p = schedule(m, i, w - 1 - st)
                assert ptr == 0x3608 + 72 * p
                assert 0 <= p < m + t and all(
                    c is None or c < plain + 2 * t for c in pairs[p]
                )
                sources[p].add(plain + i)
                visited |= 16 << (5 * p)
                loads += 1
            assert end == base
            # VerifyCoverage.update (machine delta) vs the full visit set.
            y = (d - 10) & MASK
            delta = y if y >> 63 else 0
            flags = (adjusted + delta * spread) & MASK
            hits = sum(16 << (5 * p) for p in range(len(pairs)) if limits[p] <= d)
            assert flags & required == hits == visited
    # In each tier every possible witness already has its endpoint fixed.
    known = set(range(plain + 6, plain + 9))
    for group, remaining in [([m + 2], plain + 4), ([m, m + 1], plain), (range(m), 0)]:
        for p in group:
            assert sources[p] and sources[p] <= known
        known.update(c for p in group for c in pairs[p] if c is not None)
        assert known == set(range(remaining, plain + 9))
    return loads


def check_cuts(l):
    plain, width, short, target = ROWS[l]
    tops = [width - 1 - (c < short) for c in range(plain + 9)]
    assert tops == ([53] * 21 if l % 2 == 0 else [42 - (l == 3)] + [42] * 21)
    assert 0 < target < sum(tops)
    tested = 0
    for c, top in enumerate(tops):
        assert c < 32 and top < 128
        for issued in range(top + 1):
            b = top - issued
            for d in range(top + 1):
                a = top - d
                # Last to first until the submitted literal or the issued cut.
                steps = range(top - 1, max(a, b) - 1, -1)
                assert len(steps) == min(d, issued)
                if d > issued:
                    assert 0 <= a <= b - 1 < top and b - 1 in range(a, top)
                    assert (b - 1 == 0) == (issued == top - 1 and d == top)
                else:
                    assert b <= a and top - len(steps) == a
                tested += 1
    return tested


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that checks are enabled.")
    table = pointers()
    for l in range(4):
        print(
            f"HT{l}: {check_selector(table,l)} halfword loads, {check_cuts(l)} cut pairs"
        )


if __name__ == "__main__":
    main()
