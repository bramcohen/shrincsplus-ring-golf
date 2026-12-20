"""Check forward selection and the pools available to later failed slots."""
from itertools import combinations


def check():
    count = 0
    for mask in range(16):
        slots = [i for i in range(4) if mask >> i & 1]
        for total in range(len(slots), 8):
            def visit(pool, used, left):
                assert not pool.intersection(used)
                assert len(pool)+len(used) == total
                if not left:
                    return 1
                return sum(visit(pool-set(x), used.union(x), left[1:])
                           for x in combinations(pool, 1))
            mass = visit(set(range(total)), set(), slots)
            expected = 1
            for j in range(len(slots)):
                expected *= total-j
            assert mass == expected
            count += 1
    print(count, "mask draws")


if __name__ == "__main__":
    check()
