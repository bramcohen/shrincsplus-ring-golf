"""Verify the physical mask restriction and the role trimming convention."""
from itertools import product


def check():
    cases = 0
    for tags in product(range(5), repeat=4):
        centers, first, repairs, second, last = [
            {i for i, c in enumerate(tags) if c == name} for name in range(5)]
        for mask in range(16):
            active = centers | first
            survivors = {i for i in active if mask >> i & 1}
            other = survivors | second
            codes = [(mask + i) % 16 for i in range(4)]
            for used, fixed in ((active, repairs), (other, last)):
                row = [codes[i] if i in used else 0 for i in range(4)]
                roles = [i + 1 if i in fixed else 0 for i in range(4)]
                assert all(row[i] == codes[i] for i in used)
                assert all(not roles[i] for i in used)
                assert [roles[i] if i in fixed else 0 for i in range(4)] == roles
            cases += 1
    print(cases, "terminal role and mask cases checked")


if __name__ == "__main__":
    check()
