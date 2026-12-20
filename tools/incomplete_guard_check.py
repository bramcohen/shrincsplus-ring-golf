"""Check fresh guard contributors against all eight-bit prefixes and all outer sites."""
from itertools import product
from math import comb, factorial, perm


def guard():
    counts = [0, 0]
    offsets = (512, -512, 513, -513, 1024, -1024)
    for word in range(256):
        for offset in offsets:
            start = (word + offset) % 2049
            for r in range(8):
                prefix = word >> (8-r)
                for site in (prefix, prefix+1024, prefix+1025):
                    assert (start - (site << (8-r))) % 2049 >= 1 << (8-r)
            for r in range(1,9):
                t = word >> (8-r)
                for j in range(10-r):
                    n = 1 << j
                    for x in range(n//2+1):
                        site = (1024 + (t ^ 1)*n + (x if t & 1 else n-x)) % 2049
                        if r+j <= 8:
                            assert (start-(site << (8-r-j))) % 2049 >= 1 << (8-r-j)
                            counts[0] += 1
                        else:
                            for bit in (0,1):
                                if site != (2*start+bit) % 2049:
                                    continue
                                counts[1] += 1
                                for b in (0,1):
                                    other = (2*word+b) % 2049
                                    assert other not in (site,(2*start+1-bit)%2049)
                                    assert not {(2*site+e)%2049 for e in (0,1)} & {
                                        (2*other+e)%2049 for e in (0,1)}
    return counts


def factors():
    checks = 0
    for n, d, m in product(range(29), range(5), range(5)):
        if d+m <= min(n,4):
            assert perm(n,d+m) == comb(n,d)*comb(n-d,m)*factorial(d)*factorial(m)
            checks += 1
    return checks


if __name__ == "__main__":
    print(guard(), factors())
