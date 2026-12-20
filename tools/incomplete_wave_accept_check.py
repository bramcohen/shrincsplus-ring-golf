"""Check selecting a sufficient prefix in every nonempty feasible inventory."""
from itertools import product


def test():
    count = 0
    for w in range(1, 10):
        for a, b, c in product(range(5), repeat=3):
            tail = b*(w//2)+c*(w//3)
            for demand in range(1, w*a+tail+1):
                top = min(a+b+c, (demand+w-1)//w)
                chosen = min(a, top)
                assert chosen <= a and 0 <= chosen <= top
                assert demand-w*chosen <= tail
                count += 1
    print(count, "prefix choices")


if __name__ == "__main__":
    test()
