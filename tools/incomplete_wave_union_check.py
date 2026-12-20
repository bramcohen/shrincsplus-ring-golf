"""Test the union bound with overlapping marks and empty helpers."""
from itertools import product


def check():
    count = 0
    for inner, h in [(False, 10), (False, 11), (True, 10)]:
        scale = 2**(h-10)
        segment = set(range(512, 768) if inner else range(512*scale))
        menu = [(set(), 0)]
        for i in range(4):
            for x in range(2**i+1):
                w = 2**(h-i-1)
                points = segment.intersection(range((2*x-1)*w, (2*x+1)*w))
                if points:
                    menu.append((points, len(points)))
        for chosen in product(menu, repeat=3):
            union = set().union(*(z for z, _ in chosen))
            assert len(union) <= sum(w for _, w in chosen)
            count += 1
    print(count, "marker unions")


if __name__ == "__main__":
    check()
