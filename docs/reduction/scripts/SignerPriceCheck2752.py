"""Rational bounds for the all-stage success surcharge in SignerPriceCheck2752.md."""
from ast import literal_eval
from fractions import Fraction as Q
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("This check requires assertions")

SRC = Path(__file__).resolve().parents[3] / 'src'
SHEET = (SRC / 'Uniform2752StrictSheet.lean').read_text()
CENSUS = (SRC / 'Uniform2752ScreenCensus.lean').read_text()
PRICES = [t[0] for t in literal_eval(re.search(r'^  ws := (\[.*\])$', SHEET, re.M)[1])]
DATA = [tuple(map(int, fields.split(','))) for fields in re.findall(
    r'⟨([\d,\s]+)⟩', CENSUS.split('def data :')[1].split('def newV')[0])]
assert len(DATA) == 4
assert PRICES[1:8] == [811372, 828683, 852862, 616738, 970458, 617736, 154]
assert PRICES[10:12] == [2210765, 2100739]
RATE = 1 + Q(29613841, 10**13)
ACCEPT = Q(2**81 * 39 * 135 * 255**15 * 16773 * 5713, 2**256)
WEIGHTS = [Q(745, 1044), Q(943, 3393), Q(115, 13572)]
assert sum(WEIGHTS) == 1
SHARED = [Q(36, 2160*4992*512), Q(6, 2160*512), Q(6, 2160)]
LIMIT = [1150000, 1100000, 1090041, 1328199]
MOD = [128, 124, 78, 90]
CAP = [12250, 11800, 9270, 10988]
LOSS = [Q(39, 2**36) + Q(1, 2**79), Q(1, 2**33) + Q(1, 2**85),
        Q(1, 2**38) + Q(1, 2**86), Q(1, 2**44) + Q(1, 2**86)]


def ceiling(x, scale):
    return Q(-(-x.numerator * scale // x.denominator), scale)


def power(x, n):
    """Upper bound a nonnegative power, charging rounding at every product."""
    assert x >= 0 and n >= 0
    y = Q(1)
    while n:
        if n % 2:
            y = ceiling(y*x, 2**256)
        x = ceiling(x*x, 2**256)
        n //= 2
    return y


def price(blocks):
    return power(RATE, blocks)


assert power(1/RATE, 3744996) * 65536 < 1
width = sum(w * price(n) for w, n in zip(WEIGHTS, PRICES[1:4]))
assert 5 * max(map(price, PRICES[1:4])) <= 6 * width
ordinary = [width, *map(price, PRICES[4:7])]
hard = [width*price(1250000), price(1870411), *map(price, PRICES[10:12])]
assert all(used <= limit for used, limit in zip(
    [1866859, 2210764, 2100738], [1870411, *PRICES[10:12]]))

for i, (w, k, limits, fixed) in enumerate([
        (16, 25, [12250, 2640, 1250, 616], 780143),
        (32, 17, [12250, 2640, 1250, 162, 274], 793974),
        (64, 15, [12250, 2640, 1250, 162, 77, 211], 807293)]):
    slots = sum(c * (2 << depth) for depth, c in enumerate(limits))
    menu = 8*w*(2*k + 20)
    cost = fixed + 97 + slots + menu + LIMIT[0]
    assert cost <= PRICES[i+1] + 1250000
    bank = 8*((0x100000 - 0x80000)//64)
    uniform = fixed + 97 + slots + bank + LIMIT[0]
    slack = PRICES[i+1] + 1250000 - uniform
    assert bank == 65536 and slack == [10680, 12656, 16316][i]
    print('width', w, 'first-list bound', cost, 'whole-cache bound', uniform, 'slack', slack)

a, f = [], []
for i, (_, old, nx, ns, good, carries, mult, _) in enumerate(DATA):
    assert 0 < good < ns < nx and (2**24//131)*nx*carries <= 2**144
    x = Q((2**24//131)*good, 2**144)
    assert RATE*(1-x) < 1
    assert RATE*x/(1-RATE*(1-x)) <= Q(mult, 10**10)
    bucket = 2*MOD[i]*power(1+Q(1, MOD[i])+Q(1, 2**120), CAP[i]) / 2**257
    veto = ceiling(Q(nx-good, nx), 10**7)**14
    bad = Q(1, 2**[19, 23, 28, 34][i])
    base = LOSS[i] + bucket + veto
    assert base + power(1-x, old) < bad
    failure = base + power(1-x, LIMIT[i]) + (bad/8192 if i < 2 else 0)
    assert failure < bad
    a.append(ordinary[i]*Q(mult, 10**10) + hard[i]*bad)
    f.append(hard[i]*(failure if i < 2 else bad+veto))

v = Q(1)
for j in range(14, -1, -1):
    value = price(154)
    repeats = Q(0)
    for k in range(4):
        value = a[k]*value + f[k]*v
        if k < 3:
            term = SHARED[k]*value
            for factor in hard[k+1:]:
                term *= factor
            repeats += term
    paid = RATE*ACCEPT*(value + Q(6*j, 5)*repeats)
    skip = RATE*(1-ACCEPT+ACCEPT*Q(j, 360))
    assert 0 <= skip < 1
    v = ceiling(paid/(1-skip), 10**6)
    assert v >= 1 and paid + skip*v <= v
    print('j', j, 'value in millionths', int(v*10**6))

assert v <= Q(20323937922, 10**6) < 20324
assert price(395261)*v <= Q(65517501596, 10**6) < 65536
print('moment in upper millionths', int(ceiling(price(395261)*v, 10**6)*10**6))
