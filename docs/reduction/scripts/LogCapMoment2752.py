"""Rational check of the capped 15-payment price with the keygen tree moment."""
import ast
from fractions import Fraction as F
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

src = Path(__file__).resolve().parents[3] / "src"
sheet = (src / "Uniform2752StrictSheet.lean").read_text()
census = (src / "Uniform2752ScreenCensus.lean").read_text()
data = census.split("def data :", 1)[1].split("def newV", 1)[0]
rows = [tuple(map(int, x.split(","))) for x in re.findall(r"⟨([\d,\s]+)⟩", data)]
assert len(rows) == 4
ws = ast.literal_eval(re.search(r"^  ws := (\[.*\])$", sheet, re.M)[1])
zr = 1 + F(29613885, 10**13)
alpha = F(2**81 * 39 * 135 * 255**15 * 16773 * 5713, 2**256)


def up(x, scale):
    return F(-(-x.numerator * scale // x.denominator), scale)


def power(x, n):
    assert x >= 0 and n >= 0
    value = F(1)
    for bit in bin(n)[2:]:
        value = up(value**2 * (x if bit == "1" else 1), 2**512)
    return value


def factor(a, b, c, d, e):
    assert 16*a*d <= (b*d+c)*3744996
    assert e**d >= 2**c * (10**12)**d
    return F(e << b, 10**12)


assert power(1/zr, 3744996) < F(1, 65536)
z = [factor(*w) for w in ws]
assert [w[0] for w in ws[:8]] == [395198, 811372, 828683, 852862, 616738, 970458, 617736, 154]
assert [w[0] for w in ws[10:12]] == [2210765, 2100739]
weights = (F(745, 1044), F(943, 3393), F(115, 13572))
width = sum(a*b for a,b in zip(weights, z[1:4]))
assert sum(weights) == 1 and max(z[1:4]) <= F(6,5)*width
hard = [width*factor(1250000, 5, 637, 1871, 1266159932313),
        factor(1870411, 7, 6558, 6617, 1987677325728), z[10], z[11]]
loss = [F(39, 2**36)+F(1, 2**79), F(1, 2**33)+F(1, 2**85),
        F(1, 2**38)+F(1, 2**86), F(1, 2**44)+F(1, 2**86)]
reuse = [F(36, 2160*4992*512), F(6, 2160*512), F(6, 2160)]
success, fail = [], []
for i, (_, old, nx, ns, good, ct, sr, _) in enumerate(rows):
    limit = [1150000, 1100000, 1090041, 1328199][i]
    mod, cap = [(128,12250), (124,11800), (78,9270), (90,10988)][i]
    delta = 2*mod * power(1+F(1,mod)+F(1,2**120), cap) / 2**257
    bound = F(1, 2**[19,23,28,34][i])
    x = F((2**24//131)*good, 2**144)
    assert 0 < good < ns < nx and (2**24//131)*nx*ct <= 2**144
    assert 1-zr*(1-x) > 0 and F(sr,10**10) >= zr*x/(1-zr*(1-x))
    veto = up(F(nx-good,nx), 10**7)**14
    base = loss[i] + veto
    assert base + power(1-x,old) + delta < bound
    risk = base + power(1-x,limit) + delta + (bound/8192 if i<2 else 0)
    assert risk < bound
    success.append([width,*z[4:7]][i]*F(sr,10**10) + (bound*hard[i] if i<2 else 0))
    fail.append(hard[i]*(risk if i<2 else bound+veto))


def paid(v, j):
    y, extra = z[7], 0
    for i in range(4):
        y = success[i]*y + fail[i]*v
        if i < 3:
            a = y*reuse[i]
            for h in hard[i+1:]:
                a *= h
            extra += a
    return y + F(6*j,5)*extra


def solve(slots):
    v = F(1)
    for j in reversed(range(slots)):
        skip = 1-alpha + alpha*F(j,360)
        gap = 1-zr*skip
        assert gap > 0
        cost = paid(v,j)
        v = up(zr*alpha*cost/gap, 10**6)
        assert v >= 1 and zr*(skip*v+alpha*cost) <= v
    return v


v = solve(15)
assert v <= solve(26)
assert z[0]*zr*solve(26) < F(65505498629,10**6)
base = z[0]*zr*v
relaxed = base*power(zr,395260-395198)
print("V0", v, "base and relaxed upper millionths", up(base,10**6), up(relaxed,10**6))
assert relaxed < 65536
assert v == F(20323946064, 10**6)
assert relaxed <= F(65517526923, 10**6)
assert 65536 - relaxed > F(1847, 100)
assert v <= 20324 and 20324**45 <= 2**644
assert 644*3744996 <= 16*(3744996 - 395264)*45
