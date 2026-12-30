"""Compute packed Walk arrivals by shifts without general polynomial products."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from Uniform2754WorkerThreeSixInputs import scale
from Uniform2754WorkerThreeSixPrefix import marks


def step(word, early, late, bits, jump):
    if early == late:
        term = early * word
        return word + (term << bits) + (term << jump)
    return word + ((early * word) << bits) + ((late * word) << jump)


def shifted(u, b, n, y, z, ty, tz, q):
    den, num = scale(u, b)
    bits = 16 * q
    jump = bits * (q + 1)
    unit = 2 * (den // 4096)
    assert n >= y + z and (1 + 16 * (den // 2048)) ** q < 1 << bits
    word = 1
    for _ in range(n - y - z):
        word = step(word, num, num, bits, jump)
    for age, tag, size in ((2, ty, y), (3, tz, z)):
        erased = 2 if tag == 3 else tag
        count = min(erased, size)
        bonus = int(erased == 2)
        assert bonus <= count
        for rate, repeat in ((1, size - count), (2, count - bonus), (4, bonus)):
            c = 1 if tag == 3 and rate == 2 else rate
            a, h = (c if c == 4 else 0, c) if age == 2 else (c, 1)
            for _ in range(repeat):
                word = step(word, unit * a, unit * h, bits, jump)
    return word


def fresh_words(u, b, mass, q):
    den, num = scale(u, b)
    unit = 2 * (den // 4096)
    assert max(1 + 3 * unit, 1 + 2 * num) <= 2**14
    for k, i, g, f, m in {(k, i, g, f, m) for k, i, g, _, f, m, _ in marks(q)}:
        r = q - k - i - g
        bits = 198 + 14 * (r + g)
        jump = (q + 1) * bits
        word = mass[k, i, g, 0, f, m, 0]
        power = 1
        for c in range(1, r + 1):
            x = mass[k, i, g, c, f, m, 0]
            y = mass[k, i, g, c, f, m, 1]
            word = step(word, num, num, bits, jump)
            if y:
                word += y * step(power, 2 * unit, unit, bits, jump)
            power = step(power, unit, unit, bits, jump)
            word += x * power
        if not word:
            continue
        for _ in range(g - m):
            word = step(word, 0, unit, bits, jump)
        for _ in range(m):
            word = step(word, 0, 2 * unit, bits, jump)
        yield k, i, g, f, m, word, bits


def verify():
    from collections import Counter
    from itertools import product
    from RetainForward2752 import refined, young

    count = 0
    for q in (6, 18, 28):
        for n in (0, q // 2, q):
            for y, z in {(0, 0), (n, 0), (0, n), (n // 2, n - n // 2)}:
                for ty, tz in product(range(4 if y else 1), range(4 if z else 1)):
                    for u, b in ((16, 1), (32, 3), (64, 4), (16, 7)):
                        args = u, b, n, y, z, ty, tz, q
                        assert shifted(*args) == refined.__wrapped__(*args)
                        count += 1
    print("ordinary", count, flush=True)
    q = 6
    mass = Counter({key: (1 << 150) + i for i, key in enumerate(marks(q))})
    count = 0
    for u, b in product((16, 32, 64), range(1, 7)):
        args = u, b, mass, q
        old = sorted(young(*args))
        assert old == sorted(fresh_words(*args))
        count += len(old)
    print("fresh", count)


if __name__ == "__main__":
    verify()
