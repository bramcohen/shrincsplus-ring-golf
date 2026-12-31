"""Check exact dyadic alignment of the four common contact bills and the tight-H bill."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import re
import runpy

assert __debug__
f = runpy.run_path(str(Path(__file__).with_name("ReaderPooledForms2752.py")))
z = f["den"][1] // 29
acc = F((1 << 81) * (39 * 135 * 255**3) * 255**12 *
        (((1 << 62) // 255**6) * 4002), 1 << 256)
scale = acc * (1 << 127)
positions = [value << 18 for value in (960*312, 960*100+32*312, 32*100)]
tickets = [745, 820, 828]
def check(entries, col, factor, mass, mass_bits, lo, hi):
    direct = F(0)
    numerator = 0
    for (k, i), pair in entries.items():
        p = mass(k, i+1)
        w = (4+k)*(i+1)
        direct += (positions[k] * F(p, 1 << mass_bits) * scale * F(tickets[k], 29*z)
                   * F(pair[col], (1 << 192)*factor) / 2**w)
        numerator += positions[k]*tickets[k]*p*pair[col] << (168-w)
    aligned = scale * F(numerator, (1 << (mass_bits+192+168))*29*z*factor)
    assert direct == aligned <= hi
    assert lo is None or lo <= aligned
    return numerator.bit_length(), float(aligned)


def pooled(k, j):
    return f["banks"][k][j]


for name, bounds in (
    ("Alias29CostLiteral", [(None, F(28404, 10**6)), (None, F(13267, 10**6))]),
    ("Alias29AdaptivePrices", [(F(2830950865, 10**11), F(2830950866, 10**11)),
                               (F(1262530812, 10**11), F(1262530813, 10**11))]),
):
    entries = {(int(k), int(i)): (int(a), int(b)) for k,i,a,b in re.findall(
        r"^  \| (\d+),(\d+) => \((\d+),(\d+)\)$", f["src"](name), re.M)}
    assert len(entries) == 84
    for col, (lo, hi) in enumerate(bounds):
        factor = 82 if col and name == "Alias29AdaptivePrices" else 1
        print(name, col, *check(entries, col, factor, pooled, 200, lo, hi))

cap, values = f["entries"][1]
assert cap == 611382492


def row_h(k, j):
    return max(f["up"]((((1 << 40)+cap)*tickets[k])**j * values[2*k+y],
                       factorial(j)*f["den"][y]**j) for y in range(2))


print("Alias29AdaptiveH", *check(entries, 1, 82, row_h, 160,
                                  None, F(1267759042, 10**11)))
