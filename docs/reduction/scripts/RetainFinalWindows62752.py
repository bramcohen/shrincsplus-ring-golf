"""Check terminal subtotals directly from the eight committed mass lists."""
from contextlib import redirect_stdout
from functools import cache
from io import StringIO
from math import ceil
from fractions import Fraction
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainExactSix2752 import deck, weight, refined, digits
from RetainColdJoin62752 import joined, cold


def read(band):
    mod = "RetainSeventh62752" if band == 7 else f"RetainSixthBand{band}62752"
    data = (ROOT/"src"/(mod+".lean")).read_text()
    label = "direct7" if band == 7 else f"targets6_{band}"
    body = data.split(f"def {label} : Batch Output := [", 1)[1].split("]", 1)[0]
    for line in body.strip().splitlines():
        flag, state, mass = re.fullmatch(
            r"\(\((true|false),⟨([0-9,]+)⟩\),([0-9]+)\),?", line.strip()).groups()
        if band == 7:
            assert flag == "false"
        off = 2 if band == 7 else int(flag == "true")
        yield (off, *map(int, state.split(","))), int(mass)


@cache
def price(off, k, x, y, z, tx, ty, tz):
    n = 6-k-x
    word = refined(16, 7, n, y, z, ty, tz, 6)
    subtotal = 0
    for e, late, digit in digits(word, n, 6, 96):
        if k+e+late > 4:
            continue
        rows = joined(k, e, late, off, x, tx)
        total = sum(w * cold(n-e-late, y, z if d == 0 else 0,
                             ty, tz if d == 0 else 0)[u, j]
                    for (d, u, j), w in rows.items())
        subtotal += digit * 4096**(6-e-late) * 23120**(6-k-e-late) * total
    return subtotal


@cache
def subtotals(band):
    with redirect_stdout(StringIO()):
        return [price(*key)*mass for key, mass in read(band)]


def check():
    bands = [subtotals(i) for i in range(8)]
    assert list(map(len, bands)) == [0, 592, 1010, 1334, 864, 320, 48, 687]
    den = deck(16, 1, 6)
    factor, rem = divmod(den, deck(16, 7, 6))
    assert not rem
    total = sum(map(sum, bands[:7])) + factor*sum(bands[7])
    cost = weight(16, 6)*Fraction(total, 2**192*den)
    assert ceil(cost*10**9) == 218599
    return total, cost


if __name__ == "__main__":
    amount, cost = check()
    print("width", 16, "ticks", ceil(cost*10**9), "numerator", amount)
