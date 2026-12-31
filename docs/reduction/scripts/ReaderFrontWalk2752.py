"""Check the compact main and extra walk against scalar levels and all twenty literal tables."""
import ast
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from math import comb, perm, prod
import re
import subprocess


def source(name):
    path = "3ebc95883:src/Uniform2752" + name + ".lean"
    return subprocess.check_output(["git", "show", path], text=True)


def table(name, tag):
    return ast.literal_eval(source(name).split(tag)[1].split("\n\n")[0])


assert __debug__
rates = [30,31,32,33,34,35,36,37,38,40,41,43,45,46,50,52,53,63,65,66]
gaps = table("RetainedFrontGaps", "def gapTab : List (List Nat) := ")
keys = []
for n, items in re.findall(r"def keyC(\d+) .*?:=\n  (\[.*\])", source("RetainedFrontMenus")):
    assert len(keys) == 64 * int(n)
    keys.extend(ast.literal_eval(items))
lanes = range(len(rates))
guard = sum(1 << (512*j + 511) for j in lanes)
mask = guard - (guard >> 511)
units = [sum(1 << (1536*j) for j in range(len(rates[t::3]))) for t in range(3)]
stats = Counter()
scalar_rows = {}
zero = [0]*8


def check_scalar(best, key):
    rows = scalar_rows.get(key)
    if rows:
        for target, candidate in zip(best, rows, strict=True):
            for h, v in enumerate(candidate):
                if v > target[h]:
                    target[h] = v


def check_sum(acc, best, terms):
    for target, row in zip(acc, best, strict=True):
        for h, x in enumerate(row):
            if x:
                for col, w in terms:
                    target[21*h+col] += x*w


def scalar_zero():
    return [zero.copy() for _ in rates]



def maximum(x, y):
    bits = ((guard + x - y) & guard) >> 511
    take = (bits << 511) - bits
    return (x & take) | (y & (mask ^ take))


def ceiling(a, b):
    return (a+b-1)//b


def scalar(i, m, g, c, r):
    d = max(1, 104*g)
    a, b, k = perm(r, m), 2048**m, 0
    while 8*k < c and m+k < 29:
        x, y = (r-m-k)*12*g, 2048*(c-8*k)
        if y*d <= x*max(d, (k+1)*1024):
            break
        a, b, k = a*x, b*y, k+1
    v = [0]*8
    for l in range(k+1):
        h = min(7, i+l)
        v[h] = max(v[h], ceiling(a << 224, b))
        a *= (i+l+1)*(k-l)*1024
        b *= (l+1)*d
    return v


@lru_cache(None)
def inputs(mk, lo, hi):
    return [sum(perm(r,mk) << (1536*j) for j,r in enumerate(rates[t::3]) if lo <= r < hi)
            for t in range(3)]


@lru_cache(None)
def levels(i, m, g, c):
    out = [0]*8
    if m > 29 or c > 8*(29-m):
        return out
    d = max(1,104*g)
    top = 67
    last = max(0, ceiling(c,8))
    for k in range(last+1):
        if k == last:
            low = 0
        elif not g:
            low = 67
        else:
            low = m+k+ceiling(2048*(c-8*k)*d, 12*g*max(d,1024*(k+1)))
        if not any(low <= r < top for r in rates):
            top = min(low,top)
            continue
        stats["intervals"] += 1
        parts = inputs(m+k,low,top)
        top = low
        z = 2048**(m+k)*prod(c-8*j for j in range(k))
        for l in range(k+1):
            h = min(7,i+l)
            if i+l > 7 and (i+l)*(k-l+1)*1024 <= l*d:
                break
            a = (1<<224)*(12*g)**k*comb(i+l,l)*perm(k,l)*1024**l
            b = z*d**l
            s = 176+b.bit_length()
            assert s+282 <= 1536
            coeff = (a<<s)//b
            packed = 0
            for t, x in enumerate(parts):
                e = units[t]
                y = ((coeff*x+((1<<s)-1)*e)>>s) & (((1<<282)-1)*e)
                packed |= y << (512*t)
            stats["vectors"] += 1
            out[h] = maximum(out[h],packed)
    assert g <= 128
    scalar_rows[i,m,g,c] = []
    for j,r in enumerate(rates):
        expected = scalar(i,m,g,c,r)
        scalar_rows[i,m,g,c].append(expected)
        assert all((out[h] >> (512*j)) % (1<<512) == v for h,v in enumerate(expected))
    stats["profiles"] += 1
    return out


def join(x,y):
    return [maximum(a,b) for a,b in zip(x,y)]


def literals(name):
    return {int(i):dict(ast.literal_eval(s)) for i,s in
            re.findall(r"^  \| (\d+) => (\[.*\])$", source(name), re.M)}


def rounded(x,i,j):
    return ceiling((x >> (512*j)) % (1<<512),91*26**i)


main = [[0]*168 for _ in rates]
reference = [literals(f"RetainedFrontMainR{r}") for r in rates]
assert all(len(tab) == 30 for tab in reference)
for i in range(30):
    bins = table("InteriorBandSieveBinsData"+str(i), "rows : Rows := ")
    acc = [0]*168
    control = [[0]*168 for _ in rates]
    assert all(0 <= e < 3 for m,e,rows in bins)
    assert sum(w for m,e,rows in bins for low,terms in rows for col,w in terms) < 1<<226
    for m,e,rows in bins:
        gs = [g for g in reversed(gaps[3*m+e]) if m>5 or g>36]
        assert gs == sorted(set(gs),reverse=True)
        assert [a for a,_ in rows] == sorted((a for a,_ in rows),reverse=True)
        best = [0]*8
        check = scalar_zero()
        n = 0
        for low,terms in rows:
            if i == 0:
                if low not in gs:
                    continue
                best = levels(i,m,low,4*low-72-4*e)
                check = scalar_zero()
                check_scalar(check,(i,m,low,4*low-72-4*e))
            else:
                while n < len(gs) and gs[n] >= low:
                    g = gs[n]
                    best = join(best,levels(i,m,g,4*g-72-4*e))
                    check_scalar(check,(i,m,g,4*g-72-4*e))
                    n += 1
            check_sum(control,check,terms)
            for col,w in terms:
                for h,x in enumerate(best):
                    acc[21*h+col] += x*w
    for t,x in enumerate(acc):
        for j in lanes:
            assert rounded(x,i,j) == reference[j][i].get(t,0), (i,t,j)
            assert (x >> (512*j)) % (1<<512) == control[j][t]
            main[j][t] += rounded(x,i,j)
    levels.cache_clear()
    scalar_rows.clear()

for j in lanes:
    assert table(f"RetainedFrontMainR{rates[j]}","def mainTab : List Nat := ") == main[j]
print("main",stats)
weights = defaultdict(list)
for part in range(4):
    src = source("RetainedFrontAgg"+str(part))
    pieces = Counter(re.findall(r"def (AW\d+_\d+) : AT",src))
    used = Counter()
    for c,body in re.findall(r"def AW(\d+) : AT :=\n  (.*)",src):
        refs = re.findall(r"AW\d+_\d+",body)
        assert all(x.startswith("AW"+c+"_") for x in refs)
        used.update(refs)
    assert pieces == used and all(n == 1 for n in used.values())
    for col,s in re.findall(r"def AW(\d+)(?:_\d+)? : AT :=\n  (.*)",src):
        weights[int(col)].extend((int(k),int(w)) for k,w in re.findall(r"\bal (\d+) (\d+)",s))
assert sum(w for row in weights.values() for k,w in row) == 30728856099
extra = [[0]*168 for _ in rates]
reference = [literals(f"RetainedFrontExtraR{r}") for r in rates]
assert all(set(tab) == set(weights) for tab in reference)
for col,row in weights.items():
    acc = [[0]*8 for _ in range(6)]
    control = [[[0]*168 for _ in rates] for _ in range(6)]
    for key,w in row:
        i,menu = keys[key]
        if i > 5:
            continue
        best = [0]*8
        check = scalar_zero()
        for m,g,c in menu:
            best = join(best, levels(i,m,g,c))
            check_scalar(check,(i,m,g,c))
        check_sum(control[i],check,[(col,w)])
        for h,x in enumerate(best):
            acc[i][h] += x*w
    for h in range(8):
        for j in lanes:
            for i in range(6):
                assert (acc[i][h] >> (512*j)) % (1<<512) == control[i][j][21*h+col]
            extra[j][21*h+col] = sum(rounded(acc[i][h],i,j) for i in range(6))
            assert extra[j][21*h+col] == reference[j][col].get(h,0), (col,h,j)
print(len(keys),len(weights),sum(map(len,weights.values())),stats)
bounds = []
for a, b in zip(main,extra,strict=True):
    total = [x+y for x,y in zip(a,b,strict=True)]
    bounds.append([max(sum(total[21*h+7*f+z] for f in range(first,3)) for h in range(8))
                   for first in range(3) for z in range(7)])
digests = [
    "01c00b120e897442d99df7d34218f3032f21bbb8faa9662e38a5c6369d1d9984",
    "73bcc1e0e2ca747e8598ae5c6cd59468dc68186fb95489208de0632017a1c8fe",
    "e021714f991bb30c31eabc0a9548c15b789ecc7cc9aed95dfdfe888c3a47310e",
]
for tab, expected_digest in zip((main,extra,bounds), digests, strict=True):
    raw = ''.join(str(x)+'\n' for row in tab for x in row)
    print(sum(x>0 for row in tab for x in row),sha256(raw.encode()).hexdigest())
    assert sha256(raw.encode()).hexdigest() == expected_digest
recorded = {int(r): ast.literal_eval(body) for r,body in
            re.findall(r"^  \| (\d+) => (\[.*\])$", source("RetainedFrontBound").split("def rowL :")[1], re.M)}
assert recorded == dict(zip(rates,bounds,strict=True))
