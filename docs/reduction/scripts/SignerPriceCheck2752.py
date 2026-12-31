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


def continuation(terminal_blocks, extra_per_payment=0, verbose=False):
    """Uniform additive charge before HT2 on every paid attempt, including failures."""
    v = Q(1)
    for j in range(14, -1, -1):
        value = price(terminal_blocks)
        repeats = Q(0)
        for k in range(4):
            value = a[k]*value + f[k]*v
            if k < 3:
                term = SHARED[k]*value
                for factor in hard[k+1:]:
                    term *= factor
                repeats += term
        paid = RATE*ACCEPT*price(extra_per_payment)*(value + Q(6*j, 5)*repeats)
        skip = RATE*(1-ACCEPT+ACCEPT*Q(j, 360))
        assert 0 <= skip < 1
        v = ceiling(paid/(1-skip), 10**6)
        assert v >= 1 and paid + skip*v <= v
        if verbose:
            print('j', j, 'value in millionths', int(v*10**6))
    return v


v = continuation(154, verbose=True)
assert v == Q(20323937922, 10**6) < 20324
assert price(395261)*v <= Q(65517501596, 10**6) < 65536
print('moment in upper millionths', int(ceiling(price(395261)*v, 10**6)*10**6))

for extra, start, moment in [
        (0, 20314671253, 65487628990),
        (154, 20323951537, 65517545486),
        (155, 20324011813, 65517739796),
        (248, 20329618213, 65535812933),
        (249, 20329678505, 65536007294)]:
    revised = continuation(0, extra)
    upper = ceiling(price(395261)*revised, 10**6)
    assert revised == Q(start, 10**6) and upper == Q(moment, 10**6)
    assert (revised <= 20324) == (extra <= 154)
    assert (upper <= 65536) == (extra <= 248)
    print('zero tail, extra per payment', extra, 'V0 and moment in upper millionths',
          int(revised*10**6), int(upper*10**6))


# Match the screened offer rates to the three actual child/root certificates.
# These checks read the Lean declarations. They do not validate Lean proofs.
def check_lower(i, part, siblings, setup):
    cert = (SRC / f'Uniform2752LowTables{i}Root.lean').read_text()
    children = (SRC / f'Uniform2752LowTables{i}P{part}.lean').read_text()
    bill = list(map(int, re.search(r'def J : .*?⟨([0-9, ]+)⟩', cert)[1].split(',')))
    modulus, cap, hits = bill[:3]
    modulus += 1
    _, count, _, _, screened, _, mult, _ = DATA[i+1]
    assert hits == (2**24//131)*screened
    assert modulus == MOD[i+1] and cap == [10611, 9270, 10988][i]
    left, right = siblings
    assert f'Trees.ht{i} = .join {modulus} {cap} {count} {left}.shape {right}.shape' in children
    assert f'checkBill za zn J {left}.table {right}.table = true' in cert
    for side, name in zip('LR', siblings):
        declaration = children.split(f'theorem child{side} ')[1].split(':=')[0]
        assert f'Table z {1 if i == 0 else 2} {name}.shape {name}.table' in declaration
    fee = PRICES[i+4] - setup
    assert f'({bill[-1]} + 1099511627777) * 10^10 ≤ Alias29.SearchCost.pwL za 16 {fee} * {mult}' in cert
    # Use a direct lower power, rounding down at each multiplication.
    s = 2**64
    za = Q(18446798701602677371, s)
    assert power(za, 3744996) < 65536
    scale = 2**192
    lower = scale
    for _ in range(fee):
        lower = lower*za.numerator//za.denominator
    inflated = power(1 + Q(1, 2**110), 21976*1023)
    assert inflated < 1 + Q(1, 2**80)
    assert inflated * Q(bill[-1], s) <= Q(bill[-1] + 2**40 + 1, s)
    assert Q(bill[-1]+2**40+1, s) <= Q(lower*mult, scale*10**10)
    print('HT', i, 'modulus', modulus, 'root width', cap, 'fixed', setup, 'fee', fee)


check_lower(0, 3, ('c8', 'c8'), 570411)
check_lower(1, 6, ('c9', 'c16'), 917683)
check_lower(2, 3, ('c8', 'c8'), 570411)


# The half-open heap bands follow Uniform2752Trees.ht0, ht1, ht2.
# For HT1 the short groups at 248 and 496 are separate bands.
def pairs(n):
    return n*(n-1)//2


for width, half, bottom in [(16, 25, [616]), (32, 17, [162, 274]), (64, 15, [162, 77, 211])]:
    counts = [12250, 2640, 1250, *bottom, half, 5]
    count = sum((2 << depth)*pairs(n)*(8 if depth >= len(counts)-2 else 1)
                for depth, n in enumerate(counts))
    assert count < 2**30
    print('owner', width, 'pairs', count)

for i, bands in enumerate((
        [(4, 11800), (8, 2540), (16, 1214), (32, 448), (64, 293),
         (128, 129), (256, 74), (512, 64), (1024, 8)],
        [(4, 9270), (8, 2283), (16, 1185), (32, 627), (64, 344), (128, 140),
         (248, 81), (256, 81), (496, 69), (992, 9), (1984, 3)],
        [(4, 10988), (8, 2482), (16, 1237), (32, 458), (64, 293),
         (128, 135), (256, 105), (512, 64), (1024, 8)])):
    start = 2
    count = 0
    for stop, n in bands:
        count += (stop-start)*pairs(n)
        start = stop
    assert count < 2**(29 if i == 0 else 28)
    print('HT', i, 'pairs', count)

for e in [41, 46, 52]:
    incomplete = Q(1023*21976*512, 2**119)
    assert Q(255*1023, 2**(e+10)) + incomplete < Q(1, 2**(e-8))
for fixed, fee, target in zip([780143, 793974, 807293], [31132, 34612, 45472], PRICES[1:4]):
    assert fixed + 97 + fee == target
