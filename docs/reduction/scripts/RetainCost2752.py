"""Shape counts for directWord, before pruning or memoizing terminal cells."""
from collections import Counter
from math import comb

CAP = 28


def counts():
    # Key = population excluding lit, activations at 7, activations at 8.
    # Lit and first-step activations remain separate until the cutoff test.
    rows = Counter({(0, 0, 0): 1})
    for age in (1, 2, 3):
        new = Counter()
        for (total, first, second), mult in rows.items():
            for a in range(min(25-first, CAP-total) + 1):
                if age == 1 and a:
                    break
                for b in range(min(25-second, CAP-total-a) + 1):
                    for r in range(CAP-total-a-b + 1):
                        if age == 3:
                            # Age three and old are pooled on the second scan.
                            # Choose the split of a and the split of b+r.
                            left = b+r
                            weight = (a+1)*(left+1) + a*(left+1) + (a+1)*left
                        else:
                            weight = 1 + (a > 0) + (b > 0) + (r > 0)
                        new[total+a+b+r, first+a, second+b] += mult*weight
        rows = new
    result = Counter()
    for (total, a, b), mult in rows.items():
        for lit in range(CAP-total+1):
            h = lit+a
            # j from 0 to h, two tags, then j+b+1 live counts.
            result[total+lit] += mult*(h+1)*(h+2*b+2)
    return result


def states(q):
    return sum(comb(3, i)*comb(q-i+4, 4) for i in range(4) if i <= q)


def brute(q):
    def scan(n, mark):
        for hit in range(mark+1):
            for plain in range(n-mark+1):
                yield hit+plain, hit

    def transitions(state):
        lit, x, y, z, i, j, k = state
        for t, hit in scan(y, j):
            for u, _ in scan(z, k):
                for v in range(q-lit-x-y-z+1):
                    n = t+u+v
                    if n < 26:
                        for live in range(lit+n+1):
                            yield live, lit+n-live, x, y-t, 0, i, j-hit

    size = 0
    calls = 0
    for lit in range(q+1):
        for x in range(q-lit+1):
            for y in range(q-lit-x+1):
                for z in range(q-lit-x-y+1):
                    for i in range(min(x, 1)+1):
                        for j in range(min(y, 1)+1):
                            for k in range(min(z, 1)+1):
                                size += 1
                                for next_state in transitions((lit, x, y, z, i, j, k)):
                                    calls += 2*sum(1 for _ in transitions(next_state))
    return size, calls


if __name__ == '__main__':
    visits = counts()
    for q in range(6):
        assert brute(q) == (states(q), visits[q])
    # 3 widths, 15 first masks across digits, 16 second masks.
    for q in (3, 10, 20, 28):
        print(q, states(q)*12, visits[q]*720)
    print('base states', sum(states(q)*12 for q in range(3, 29)))
    print('terminal calls', sum(visits[q]*720 for q in range(3, 29)))
