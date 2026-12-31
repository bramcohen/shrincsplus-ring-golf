"""Check a proposed interval certificate on the pinned HT3 data without building Lean."""
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[3]
data = subprocess.check_output(['git', 'cat-file', 'blob',
                                'a05d63acc387557512fa1e031187ae4f715e71aa'], cwd=root)
rows = {}
tests = {}
for line in data.decode().splitlines():
    if not line.strip():
        continue
    if line[0].isalpha():
        name, _, cap, *_ = line.split()
        rows[name] = []
        tests[name] = 2*int(cap)
    else:
        a, b, _ = map(int, line.split())
        rows[name].append((a, b))

scale = 2**64
modulus = 524288
size = 7183


def up(x, y):
    return x*y//scale + 1


def power(k, x, n):
    if not k:
        return scale
    r = power(k-1, up(x, x), n//2)
    return up(x, r) if n % 2 else r


def tail(i):
    x = (modulus**2 + i*i)*scale//(modulus*(modulus+i)) + 1
    return power(13, x, i)


def value(p, t):
    a, b = p
    return a+b*t


def cheapest(sheet, t):
    return min(range(len(sheet)), key=lambda j: value(sheet[j], t))


def price(sheet, t):
    return min(value(p, t) for p in sheet)


left, right = rows['west'], rows['east']
starts = []
for t in range(size+1):
    pair = cheapest(left, t), cheapest(right, t)
    if not starts or starts[-1][1:] != pair:
        starts.append((t, *pair))
print('runs', len(starts), 'index bytes', len(str(starts).replace(' ', '')))
assert len({a for _, a, _ in starts}) == len(left) == 25
assert len({b for _, _, b in starts}) == len(right) == 25

r = scale
w = total = baseline = previous = 0
cursor = 0
for (lo, a, b), end in zip(starts, [s[0] for s in starts[1:]]+[size+1]):
    assert cursor == lo < end
    x, y = left[a], right[b]
    for t in (lo, end-1):
        assert value(x, t) == price(left, t) and value(y, t) == price(right, t)
    for t in range(lo, end):
        q = tail(t-1) if t else scale
        v = r*value(x, t)*value(y, t)
        direct = r*price(left, t)*price(right, t)
        assert direct == v
        total += max(0, v-w)*q
        baseline += max(0, direct-previous)*q
        r = up(r, 18447779266371635117)
        w, previous = v, direct
    cursor = end
limit = 18661225086720000000*27403783157529346291*scale**2
assert cursor == size+1 and total == baseline <= limit
print('slack', limit-total)
print('line evaluations', 50*(size+1), 2*(size+1)+2*52*len(starts))
print('verify grids', sum(len(rows[m])*tests[m] for m in rows),
      sum(len(rows[m])*tests[m] for m in ('west', 'east')))
