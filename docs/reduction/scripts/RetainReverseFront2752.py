"""Compare the reverse front evaluation with the coefficient recurrence."""
from math import perm
from random import Random


def reference(d, a, tickets):
    out = [0]*(d+a+1)
    for i, row in enumerate(tickets):
        v = row
        for _ in range(a-i):
            v = [2048*x+8*y for x, y in zip(v+[0], [0]+v)]
        assert len(v) == len(out)
        for j, x in enumerate(v):
            out[j] += perm(a, i)*x
    return out


def backward(r, row):
    z = 0
    for x in row:
        z = z*r+x
    return z


def compact(r, a, tickets):
    return sum(perm(a, i)*backward(r, row)*(2048*r+8)**(a-i)
               for i, row in enumerate(tickets))


def main():
    rand = Random(2752)
    count = 0
    for m in range(29):
        for a in range(m+1):
            d = m-a
            tickets = [[rand.getrandbits(96) for _ in range(d+i+1)] for i in range(a+1)]
            row = reference(d, a, tickets)
            for r in (1, 1 << (sum(row).bit_length()+7)):
                assert compact(r, a, tickets) == backward(r, row)
                count += 1
    print(count, "reverse evaluations")


if __name__ == "__main__":
    main()
