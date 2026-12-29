"""Independent integer snapshots for the Walk at loads seven through nine, before any stage division."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import deck, digits, kind, refined, scale, streams, terminal_fees, terms, weight, young


def ordinary(q, u, b, states):
    for (k, x, y, z, tx, ty, tz, inc), mass in states:
        n = q-k-x
        word = refined(u, b, n, y, z, ty, tz, q)
        for e, late, digit in sorted(digits(word, n, q, 16*q), key=lambda t: (t[0]+t[1], t[0])):
            rem = min(y, n-e-late)
            yield (k, x, rem, e+late, tx, ty if rem else 0, inc, 1, e), digit*mass


def starts(q, u, b, prefix):
    for k, x, y, tx, ty, word, bits in sorted(young(u, b, prefix, q)):
        for e, late, digit in sorted(digits(word, q-k-x, q, bits), key=lambda t: (t[0]+t[1], t[0])):
            rem = min(y, q-k-x-e-late)
            yield (k, x, rem, e+late, tx, ty if rem else 0, 0, 0, e), digit


def render(q, u, b, rows):
    den = scale(u, b)[0]
    radix = 16 * (255 if b == 1 else 1445)
    dest = Counter()
    for (k, x, rem, n, tx, ty, inc, seen, e), mass in rows.items():
        c = k+n
        coeff = mass * den**(q-n) * radix**(q-c)
        for h, s, tag, v in terms(kind(u, b), k, e, n-e, inc, seen):
            dest[s, c-s, x, rem, tag, tx, ty, h] += coeff*v
    return sorted(dest.items(), key=lambda entry: (sum(entry[0][:2]), entry[0]))


def walk(q, u):
    prefix = list(streams(u, q))
    states = []
    for b in range(1, 7):
        unit, residue = divmod(deck(u, 1, q), deck(u, b, q))
        assert not residue
        regular = list(ordinary(q, u, b, states))
        fresh = list(starts(q, u, b, prefix[b-1]))
        columns = Counter()
        for key, mass in regular:
            columns[key] += mass
        for key, mass in fresh:
            columns[key] += unit*mass
        states = render(q, u, b, columns)
        yield b, regular, fresh, columns, states


def score(q, u, states, fee):
    den = deck(u, 1, q)
    unit, residue = divmod(den, deck(u, 7, q))
    assert not residue
    total = sum(m * fee(key[-1], *key[:-1]) for key, m in states)
    total += unit * sum(m * fee(2, *key) for key, m in list(streams(u, q))[6].items())
    return total, weight(u, q) * Fraction(total, 2**192 * den)


def main(q):
    minimum, collect = terminal_fees(q)

    @cache
    def fee(offset, k, x, y, z, tx, ty, tz):
        n = q-k-x
        word = refined(16, 7, n, y, z, ty, tz, q)
        return sum(
            digit * 4096**(q-e-late) * 23120**(q-k-e-late)
            * collect(k, e, late, offset, x, y, z, tx, ty, tz)
            for e, late, digit in digits(word, n, q, 16*q)
            if k+e+late <= q-minimum
        )


    caps = {7: (1563959, 104190, 844),
            8: (7884025, 568936, 4594),
            9: (30398747, 2383077, 19227)}
    for u, ticks in zip((16, 32, 64), caps[q]):
        for b, regular, fresh, columns, states in walk(q, u):
            print(u, b, len(regular), len(fresh), len(columns), len(states),
                  max(v.bit_length() for v in columns.values()), flush=True)
        numerator, price = score(q, u, states, fee)
        assert ceil(price * 10**9) == ticks
        factor, rem = divmod(deck(u, 1, q), deck(u, 7, q))
        assert not rem
        target = ticks*(2**192*deck(u, 7, q)*weight(u, q).denominator)//(10**9*weight(u, q).numerator)
        assert numerator <= factor*target
        print("width", u, "ticks", ticks, "slack", float(ticks-price*10**9), "numerator", numerator, flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]))
