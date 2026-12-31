"""Compare the Terminal arrival polynomial coefficient by coefficient."""
from functools import cache
from hashlib import sha256
from itertools import product


def spare(u, b):
    if b == 0:
        return 0, u-1
    if b <= 2:
        return u, u-1
    if b == 3:
        return 2*u-1, 2*(u-1)
    if b == 4:
        return 32*u-31, 32*(u-1)
    return 1, 1


def palette(n, t):
    a = min(2 if t == 3 else t, n)
    o = int(t in (2, 3))
    return [1]*(n-a) + [1 if t == 3 else 2]*(a-o) + [4]*o


@cache
def arrival(num, d, slots, x, y, z, ty, tz):
    factors = [(num, num)]*(slots-x-y-z)
    factors.extend((8*d if t == 4 else 0, 2*d*t) for t in palette(y, ty))
    factors.extend((2*d*t, 2*d) for t in palette(z, tz))
    out = {(0, 0): 1}
    for a, b in factors:
        new = out.copy()
        for (e, l), v in out.items():
            new[e+1, l] = new.get((e+1, l), 0) + a*v
            new[e, l+1] = new.get((e, l+1), 0) + b*v
        out = new
    return out


def check(q, two=False):
    checked = legal = kept = 0
    digest = sha256()
    for k in range(q+1):
        n = q-k
        kept += 2*(min(n, 2)+1-int(two and n > 0))
        for x in range(n+1):
            for y in range(n-x+1):
                for z in range(n-x-y+1):
                    a = max(min(y, 2), int(two and n > 0))
                    b = n-a
                    for ty, tz in product(range(4 if y else 1), range(4 if z else 1)):
                        legal += 2
                        for u, date in product((16, 32, 64), range(8)):
                            rates = spare(u, date)
                            left = arrival(*rates, n, x, y, z, ty, tz)
                            right = arrival(*rates, n, 0, a, b, 2 if a else 0, 2 if b else 0)
                            for key, v in left.items():
                                diff = right.get(key, 0)-v
                                assert diff >= 0, (q, k, x, y, z, ty, tz, u, date, key)
                                digest.update(f'{diff}\n'.encode())
                                checked += 1
    print(q, legal, kept, checked, digest.hexdigest())


if __name__ == '__main__':
    for q in range(3, 7):
        check(q)
    for q in range(3, 7):
        check(q, True)
