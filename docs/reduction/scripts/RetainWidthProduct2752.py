"""Check the exact numerator of the first two free factors with the root."""
from math import comb


def check():
    bits = count = 0
    for q in range(3, 29):
        for u in (16, 32, 64):
            v = u - 1
            for r in range(1, q + 1):
                free = q - r
                for n in range(free + 1):
                    for e in range(free - n + 1):
                        ways = comb(q, r) * comb(free, n) * comb(free - n, e)
                        num = ways * u**(n+e) * v**(free-n-e) * (64//u)**q
                        assert num * v**(n+e) * u**q == ways * v**free * u**(n+e) * 64**q
                        assert num <= 256**q
                        bits = max(bits, num.bit_length())
                        count += 1
    return count, bits


if __name__ == "__main__":
    assert check() == (94380, 206)
    print("94,380 width products, maximum numerator length 206 bits")
