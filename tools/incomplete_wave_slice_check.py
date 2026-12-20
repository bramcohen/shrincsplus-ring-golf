"""Enumerate every entry state with no fourth class through capacity 28."""
from itertools import product
from math import factorial


def test():
    full = {(k, a, u, c, 0) for k, a, u, c in product(range(29), repeat=4)
            if k+a+u+c <= 28}
    states = set()
    for i in range(29):
        for j in range(29-i):
            for k in range(i+1):
                for y in range(j+1):
                    s = (k, i-k, j-y, y, 0)
                    assert s not in states
                    assert factorial(i)*factorial(j) % factorial(k) == 0
                    states.add(s)
    assert states == full
    print(len(states), "entry states")


if __name__ == "__main__":
    test()
