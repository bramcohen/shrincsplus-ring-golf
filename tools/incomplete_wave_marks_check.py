"""Run common plans on inventories from each retained width schedule."""
from itertools import product

from incomplete_wave_plan_check import mass, plan


def test():
    count = 0
    for inner, depth in product(range(2), range(3, 9)):
        widths = tuple(1024//2**j-512//2**depth for j in range(2+inner, depth+1))
        assert all(w > 0 for w in widths) and tuple(sorted(widths, reverse=True)) == widths
        for need in (1, 9, 35, 108, 220):
            plans = [plan(widths, need, 6, branch) for branch in range(3)]
            for ns in product(range(3), repeat=len(widths)):
                if sum(ns) > 6 or sum(w*n for w, n in zip(widths, ns)) < need:
                    continue
                for tree in plans:
                    assert mass(tree, widths, ns) >= 1
                    count += 1
    print(count, "width-schedule certificates")


if __name__ == "__main__":
    test()
