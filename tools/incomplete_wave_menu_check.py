"""Enumerate the fixed list of choices and compare with the plan on each stock."""
from fractions import Fraction as F
from itertools import product

from incomplete_wave_plan_check import mass, plan


def menu(tree, widths):
    if tree[0] == "grant":
        return [(F(1), ())]
    if tree[0] == "zero":
        return []
    if tree[0] == "fraction":
        need = tree[1]
        return [(F(min(w, need), need), (0,)*i+(1,)) for i, w in enumerate(widths)]
    return [(weight, (m,)+counts) for m, sub in enumerate(tree[1])
            for weight, counts in menu(sub, widths[1:])]


def test():
    total = 0
    widths = (7, 4, 2, 1)
    for need, branch in product(range(1, 16), range(3)):
        tree = plan(widths, need, 5, branch)
        choices = menu(tree, widths)
        for counts in product(range(6), repeat=4):
            if sum(counts) > 5:
                continue
            value = sum(w*(counts[len(c)-1] if branch == 1 else 1)
                        for w, c in choices if all(x <= y for x, y in zip(c, counts)))
            assert value == mass(tree, widths, counts)
            total += 1
    print(total, "menu evaluations")


if __name__ == "__main__":
    test()
