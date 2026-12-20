"""Check partitions and late-set reconstruction with both kinds of reuse."""
from itertools import product


def check():
    cases = 0
    for word in product("KVefXY.", repeat=4):
        k, v, e, f, x, y = ({i for i, mark in enumerate(word) if mark == c} for c in "KVefXY")
        owners, repairs = k | v, e | f
        for mask in range(16):
            z = y | ({i for i in range(4) if mask >> i & 1} & (owners | repairs))
            kept = z - (owners | repairs)
            late = f | x | kept
            assert (owners | e).isdisjoint(late)
            assert len(late) == len(f) + len(x) + len(kept)
            assert z == (late - f - x) | (z & repairs) | (z & owners)
            assert (owners | e) | late == owners | repairs | x | z
            cases += 1
    print(cases, "return partitions checked")


if __name__ == "__main__":
    check()
