"""Compare pair fees with the convolution over split labels and reuse counts."""
from itertools import product
from math import comb


def check():
    count = 0
    for ids in product(range(4), repeat=4):
        e1, f1, e2, f2 = ({i for i, v in enumerate(ids) if v == k} for k in range(4))
        e, f = e1 | e2, f1 | f2
        for l in range(5):
            fee = sum(comb(len(e1 | f1), r)*comb(len(e2 | f2), l-r) for r in range(l+1))
            total = 0
            for bits in product((0, 1), repeat=4):
                first = {i for i, bit in enumerate(bits) if bit}
                x, y = first & e, first & f
                if (x, y, e-x, f-y) == (e1, f1, e2, f2):
                    total += sum(comb(len(first), r)*comb(4-len(first), l-r) for r in range(l+1))
            assert fee == total == comb(4, l)
            count += 1
    print(count, "pair fee comparisons")


if __name__ == "__main__":
    check()
