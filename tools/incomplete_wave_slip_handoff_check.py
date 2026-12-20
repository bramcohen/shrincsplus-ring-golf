"""Check early/later label disjointness for next-stage records."""
from itertools import product


def check():
    count = 0
    for roles in product(range(6), repeat=5):
        centers, fresh, early, late, tail, unused = (
            {a for a, role in enumerate(roles) if role == j} for j in range(6))
        owners = centers | fresh
        for extra in (owners, early, late, owners | early | late):
            suffix = tail | extra
            pool = late | (suffix-(owners | early | late))
            assert (owners | early).isdisjoint(pool)
            assert pool == late | tail
        assert fresh.isdisjoint(early)
        assert (owners | early | late | tail).isdisjoint(unused)
        count += 1
    print(count, "record handoffs")


if __name__ == "__main__":
    check()
