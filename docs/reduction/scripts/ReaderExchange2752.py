"""Small exact checks of suffix exchange and of the required conditioning."""
from collections import Counter
from itertools import product


def words(n):
    return tuple(product(range(2), repeat=n))


def schedule(d):
    # After the first read, either skip or select a second fresh address.
    return (0, None if d[0] else 1, 2 if d[1] else None)


def move(w, d):
    out, spare = list(w), list(d)
    for j, address in enumerate(schedule(d)):
        if address is not None:
            out[address], spare[j] = d[j], w[address]
    return tuple(out), tuple(spare)


def place(table, seed, inverse=False):
    # Three chain steps. In each class the first source cell is prescribed.
    result = []
    pos = seed
    for j in range(3):
        a, b = table[2*j:2*j+2]
        pair = (b, a) if pos else (a, b)
        result.extend(pair)
        pos = pair[0] if inverse else a
    return tuple(result)


def check_chains():
    for seed in range(2):
        counts = Counter()
        for y, d in product(words(6), words(3)):
            physical = place(y, seed)
            assert place(physical, seed, True) == y
            fresh, spare = move(y[1::2], d)
            changed = tuple(v for pair in zip(y[::2], fresh) for v in pair)
            dest = place(changed, seed)
            assert place(dest, seed, True)[::2] == y[::2]
            for j, pos in enumerate((seed, y[0], y[2])):
                assert dest[2*j + pos] == physical[2*j + pos]
                assert dest[2*j + 1 - pos] == fresh[j]
            counts[dest, spare] += 1
        assert counts == Counter(product(words(6), words(3)))
    print("2 initial positions, 512 joint atoms each, chain placement and exchange pass")


def main():
    check_chains()
    prefix = words(4)
    suffix = words(3)
    tables = words(3)
    moved = Counter()
    keyed = Counter()
    fixed_input = Counter()
    for w, p, d in product(tables, prefix, suffix):
        dest, spare = move(w, d)
        moved[dest, p, spare] += 1
        keyed[w, dest] += 1
        fixed_input[d, dest] += 1
    assert moved == Counter(product(tables, prefix, suffix))
    # The table alone remains uniform. Neither conditional conclusion follows.
    assert all(sum(keyed[w, z] for w in tables) == 128 for z in tables)
    assert keyed[(0, 0, 0), (1, 1, 1)] == 0
    assert fixed_input[(0, 0, 0), (1, 0, 0)] == 0
    print(len(moved), "joint atoms, uniform with spare tape, both conditional checks pass")


if __name__ == "__main__":
    main()
