"""Check the identities relating the two unpaid words to the virtual seed.

Compare the four single-label weights after imposing every subset of
failures. Check the signed repair change of basis and the two-word
normalization separately. No packed numerical certificate is evaluated.
"""
from collections import Counter
from itertools import product
from math import comb, factorial as fac

R = 2025
D = 16*R
words = [w for w in product(range(8), repeat=4) if sum(w) == 12]
law = {w: (j+1)*R//len(words)-j*R//len(words) for j, w in enumerate(words)}


def live(p, start):
    for mask, weight in p.items():
        for d in range(start, 5):
            fail = sum(1 << j for j in range(4)
                       if j < start or j > d or (j < d and mask & (1 << j)))
            yield fail, int(d == 4), weight << (4-min(d+1, 4)+start)


def check_atoms():
    for target in words:
        p = Counter()
        for w, weight in law.items():
            p[sum(1 << i for i in range(4) if w[i] < target[i])] += weight
        dist = Counter()
        for m, s, v in live(p, 0):
            dist[m, s] += v
        for j in range(4):
            dist[15 ^ (1 << j), 2] += D//2
            for m, v in p.items():
                dist[15 if m & (1 << j) else 15 ^ (1 << j), 2] += v*8
            for m, s, v in live(p, j+1):
                dist[m, s+2] += v//2
        for M in range(16):
            def win(i, j):
                need = M & ((1 << j)-(1 << i))
                return sum(v for m, v in p.items() if m & need == need)

            def dead(i):
                return sum(win(i, j) << (3-j+i) for j in range(i, 4) if not M & (1 << j))

            def last(i):
                return win(i, 4) << i

            x = sum((0 if M & (1 << j) else D)+16*win(j, j+1)+dead(j+1)
                    for j in range(4))
            y = sum(last(j+1) for j in range(4))
            assert x % 2 == y % 2 == 0
            actual = [sum(v for (m, s), v in dist.items() if s == b and m & M == M)
                      for b in range(4)]
            assert actual == [dead(0), last(0), x//2, y//2]
    print(16*len(words), "word-mask atoms")


def powers(c):
    rho = [c, 1, 1, 3, 8, 27, 84]+[4**i*280000//1048576 for i in range(7, 29)]
    rows = [[1]+[0]*28]
    for _ in range(8):
        rows.append([sum(rows[-1][n-i]*rho[i] for i in range(n+1)) for n in range(29)])
    return rows


def check():
    check_atoms()
    pos, signed = powers(0), powers(-1)
    for d, n in product(range(9), range(29)):
        assert pos[d][n] == sum(comb(d, z)*signed[z][n] for z in range(d+1))
    print(9*29, "repair coefficients")
    count = 0
    for k in range(29):
        for H in range(29-k):
            for h in range(H+1):
                for m in range(min(4, H-h)+1):
                    for j in range(h+1):
                        # Clear both denominators in resZ. The surviving
                        # count i cancels, since 2(k+H)-(k+j+i+h-j)
                        # equals (k+h-i)+2(H-h).
                        scale = comb(H, h)*comb(H-h, m)*fac(H-h-m)*comb(h, j)
                        assert scale*fac(j)*fac(h-j)*fac(m) == fac(H)
                        assert 2*(k+H)-(k+j+h-j) == k+h+2*(H-h)
                        count += 1
    print(count, "normalizations")


if __name__ == "__main__":
    check()
