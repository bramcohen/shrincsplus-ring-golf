"""Independent integer snapshots for the load-six Walk, before any stage division."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainForward2752 import deck, digits, kind, refined, scale, streams, terminal_fees, terms, weight, young
from RetainStart62752 import certificate
from RetainSecondBand62752 import exact_rows


def ordinary(u, b, states):
    for (k, x, y, z, tx, ty, tz, inc), mass in states:
        n = 6-k-x
        word = refined(u, b, n, y, z, ty, tz, 6)
        for e, late, digit in sorted(digits(word, n, 6, 96), key=lambda t: (t[0]+t[1], t[0])):
            rem = min(y, n-e-late)
            yield (k, x, rem, e+late, tx, ty if rem else 0, inc, 1, e), digit*mass


def starts(u, b, prefix):
    for k, x, y, tx, ty, word, bits in sorted(young(u, b, prefix, 6)):
        for e, late, digit in sorted(digits(word, 6-k-x, 6, bits), key=lambda t: (t[0]+t[1], t[0])):
            rem = min(y, 6-k-x-e-late)
            yield (k, x, rem, e+late, tx, ty if rem else 0, 0, 0, e), digit


def render(u, b, rows):
    den = scale(u, b)[0]
    radix = 16 * (255 if b == 1 else 1445)
    dest = Counter()
    for (k, x, rem, n, tx, ty, inc, seen, e), mass in rows.items():
        c = k+n
        coeff = mass * den**(6-n) * radix**(6-c)
        for h, s, tag, v in terms(kind(u, b), k, e, n-e, inc, seen):
            dest[s, c-s, x, rem, tag, tx, ty, h] += coeff*v
    return sorted(dest.items(), key=lambda entry: (sum(entry[0][:2]), entry[0]))


def walk(u):
    prefix = list(streams(u, 6))
    states = []
    for b in range(1, 7):
        unit, residue = divmod(deck(u, 1, 6), deck(u, b, 6))
        assert not residue
        regular = list(ordinary(u, b, states))
        fresh = list(starts(u, b, prefix[b-1]))
        columns = Counter()
        for key, mass in regular:
            columns[key] += mass
        for key, mass in fresh:
            columns[key] += unit*mass
        states = render(u, b, columns)
        yield b, regular, fresh, columns, states


def score(u, states, fee):
    den = deck(u, 1, 6)
    unit, residue = divmod(den, deck(u, 7, 6))
    assert not residue
    total = sum(m * fee(key[-1], *key[:-1]) for key, m in states)
    total += unit * sum(m * fee(2, *key) for key, m in list(streams(u, 6))[6].items())
    return total, weight(u, 6) * Fraction(total, 2**192 * den)


def main():
    minimum, collect = terminal_fees(6)

    @cache
    def fee(offset, k, x, y, z, tx, ty, tz):
        n = 6-k-x
        word = refined(16, 7, n, y, z, ty, tz, 6)
        return sum(
            digit * 4096**(6-e-late) * 23120**(6-k-e-late)
            * collect(k, e, late, offset, x, y, z, tx, ty, tz)
            for e, late, digit in digits(word, n, 6, 96)
            if k+e+late <= 6-minimum
        )

    for u, ticks in [(16, 218599), (32, 13499), (64, 111)]:
        for b, regular, fresh, columns, states in walk(u):
            if u == 16 and b == 1:
                assert dict(states) == certificate(0, 6)
            if u == 16 and b == 2:
                assert dict(states) == sum((exact_rows(m) for m in range(7)), Counter())
            print(u, b, len(regular), len(fresh), len(columns), len(states),
                  max(v.bit_length() for v in columns.values()), flush=True)
        numerator, price = score(u, states, fee)
        assert ceil(price * 10**9) == ticks
        print("width", u, "ticks", ticks, "numerator", numerator, flush=True)


if __name__ == "__main__":
    main()
