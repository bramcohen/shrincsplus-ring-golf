"""Enumerate short returns from primary markers before assigning flags or fees."""
from fractions import Fraction as Q


def check():
    hits = tests = 0
    flags = set()
    for i in range(10):
        for x in range((1 << i)+1):
            for j in range(i+1,11):
                width = 1 << (j-i)
                for bitword in range(width):
                    tests += 1
                    y = ((1024+x)*width+bitword-1024)%2049
                    if y > 1 << j:
                        continue
                    hits += 1
                    assert j == 10
                    assert (x == 0 and y > 512) or (x == 1 << i and y < 512)
                    d = min(y,1024-y)
                    assert d < width//2
                    dest = min(Q(1,24), Q(1,2 << d.bit_length()))
                    assert Q(1,width) <= max(1,Q(24,width))*dest
                    for reflect in (False,True):
                        source_left = (x == 0) != reflect
                        dest_left = (y < 512) != reflect
                        flag = (1 if source_left else 2) | (4 if dest_left else 8)
                        flags.add(flag)
    assert flags == {6,9} and (6 | 9) == 15
    print(tests, "descendants,", hits, "opposite-edge hits")


if __name__ == "__main__":
    check()
