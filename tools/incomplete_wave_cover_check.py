"""Check splitting each shape among several admissible late subsets."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod

from incomplete_terminal_round_check import up, marked


def check():
    count = 0
    for h in range(1, 6):
        for r in range(h+1):
            if r == 1:
                continue
            for a in range(5):
                value = F(0)
                ledger = defaultdict(F)
                for lags in product([0, 4, 7], repeat=h):
                    turn = F(1, 2**(3+sum(lags)))
                    value += turn*prod(marked(a, r, i) if k < r else 2**max(0, a-i)
                                       for k, i in enumerate(lags))
                    choices = [[False, True] if i >= 4 else [False] for i in lags]
                    for L in product(*choices):
                        ledger[L] += turn/prod(map(len, choices))
                x = up(r, F(1, 2**(max(0, 4-a)*(r-1)))) if r else F(1)
                assert value <= sum(w*2**((h-sum(L))*a+sum(L)*max(0, a-4))*x**sum(L[:r])
                                    for L, w in ledger.items())
                count += 1
    print(count, "weighted covers")


if __name__ == "__main__":
    check()
