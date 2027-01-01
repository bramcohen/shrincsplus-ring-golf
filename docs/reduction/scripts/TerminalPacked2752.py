"""Count normal-order triangle calls and check the fixed 18-bit field projection."""
from hashlib import sha256

R = 1 << 18


def term(a, b):
    return 1 + R*a + (R**7)*b


def test():
    calls = 0

    def rec(fs, e, l):
        nonlocal calls
        calls += 1
        if not fs:
            return int(e+l == 0)
        (a, b), *tail = fs
        return (rec(tail, e, l) + (a*rec(tail, e-1, l) if e else 0)
                + (b*rec(tail, e, l-1) if l else 0))

    first = [1, term(8, 8)]
    for s in range(2, 7):
        first.append(first[-1]*term({2: 8, 3: 4}.get(s, 2), 2))
    digest = sha256()
    fields = codebits = factors = maxmass = 0
    for s in range(7):
        for y in sorted({min(1, s), min(2, s)}):
            z = s-y
            fs = ([(0, 4)]*(y == 2) + [(8, 8)]*(y > 0) +
                  [(2, 2)]*max(0, z-2) + [(4, 2)]*(z >= 2) + [(8, 2)]*(z >= 1))
            code = first[s] if y < 2 else first[s-1]*term(0, 4)
            direct = mass = 1
            for a, b in fs:
                direct *= term(a, b)
                mass *= 1+a+b
            assert mass < R and direct == code and len(fs) == s
            maxmass = max(maxmass, mass)
            factors += s
            codebits += code.bit_length()
            for n in range(s+1):
                for e in range(n+1):
                    i = e+7*(n-e)
                    x = rec(fs, e, n-e)
                    assert x == code // R**i % R
                    fields += 1
                    digest.update(f'{s} {y} {n} {e} {x}\n'.encode())
    print('fields calls factors mass bits', fields, calls, factors, maxmass, codebits)
    print(digest.hexdigest())


if __name__ == '__main__':
    test()
