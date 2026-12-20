"""A single policy tree for all width inventories with a given demand."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache


@lru_cache(None)
def plan(widths, need, cap, branch):
    if need <= 0:
        return ("grant",)
    if not widths or widths[0]*cap < need:
        return ("zero",)
    if branch == 1:
        return ("fraction", need)
    if branch == 2:
        return ("grant",)
    w = widths[0]
    return ("full", tuple(plan(widths[1:], need-w*m, cap-m, branch)
                          for m in range(min(cap, (need+w-1)//w)+1)))


def mass(tree, widths, counts):
    if tree[0] == "grant":
        return 1
    if tree[0] == "zero":
        return 0
    if tree[0] == "fraction":
        need = tree[1]
        return sum(c*F(min(w, need), need) for w, c in zip(widths, counts))
    return sum(mass(child, widths[1:], counts[1:])
               for m, child in enumerate(tree[1]) if m <= counts[0])


def test():
    count = 0
    for widths in ((7, 3, 1), (8, 5, 2), (4, 4, 0)):
        for cap in range(7):
            for need in range(20):
                for branch in range(3):
                    tree = plan(widths, need, cap, branch)
                    for counts in product(range(cap+1), repeat=3):
                        if sum(counts) <= cap and sum(w*c for w, c in zip(widths, counts)) >= need:
                            assert mass(tree, widths, counts) >= 1
                            count += 1
    print(count, "covered inventories")


if __name__ == "__main__":
    test()
