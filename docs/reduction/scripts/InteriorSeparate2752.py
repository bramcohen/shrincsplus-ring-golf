"""Replay strict case numerators and compare with the pooled 17-bit proposal."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2752InteriorBandTicks as ticks
import Uniform2754WorkerThreeInteriorCheap as cheap

F = ticks.F
F.terminal = lambda g: cheap.terminal(g, False)


def replay():
    for (u, q, j, b), digit in ticks.load(ROOT/'src/Uniform2752InteriorBandPlan.lean'):
        p = 0
        for e in ticks.frozen.caps(q, digit):
            prices = F.P.rates(u, q, e, j, bool(b), cover_price=F.price)
            x = F.value(u, q, j, bool(b), e, p, prices, blend=cheap.blend)
            print(u, q, e, p, j, int(b), x, flush=True)
            p = e


def compare(bills, individual):
    data = Path(bills).read_bytes()
    assert sha256(data).hexdigest() == 'bfc189cec8cc8975053346347ebd5b1f34becfbd1e978283952e87b4ddecc209'
    cases = {}
    for (u, q, j, b), digit in ticks.load(ROOT/'src/Uniform2752InteriorBandPlan.lean'):
        p = 0
        for e in ticks.frozen.caps(q, digit):
            cases[u, q, e, p, j, int(b)] = None
            p = e
    assert len(cases) == 9704
    raw = Path(individual).read_bytes()
    values = defaultdict(list)
    for line in raw.decode().splitlines():
        u, q, e, p, j, b, x = map(int, line.split())
        del cases[u, q, e, p, j, b]
        assert x >= 0
        values[u, q, e, p].append(x)
    assert not cases
    pairs = defaultdict(list)
    grants, quotas = [], []
    for line in data.decode().splitlines():
        r = line.split()
        if r[0] == 'group':
            u, q, e, p, n = map(int, r[1:6])
            xx = values.pop((u, q, e, p))
            z, y = int(r[7]), sum(xx)
            assert len(xx) == n and z <= y
            assert sha256(f'{z} {y}\n'.encode()).hexdigest() == r[6]
            pairs[q, u].append((z, y))
        elif r[0] == 'pair':
            q, u, _, _, tick, _, _, B, a, b = map(int, r[1:])
            rows = pairs.pop((q, u))
            Y = sum(y for z, y in rows)
            assert (Y*a+b-1)//b == tick
            quotas.append(B-Y)
            shares = [((z << 17)+B-1)//B for z, y in rows]
            T = sum(shares)
            for share, (_, y) in zip(shares, rows, strict=True):
                grants.append(B*share//T-y)
    assert not values and not pairs and len(quotas) == 75 and len(grants) == 631
    print(len(raw.splitlines()), sha256(raw).hexdigest())
    for ds in (quotas, grants):
        print(len(ds), min(ds), sum(d < 0 for d in ds), sum(d == 0 for d in ds))


if __name__ == '__main__':
    if len(sys.argv) == 1:
        replay()
    else:
        compare(*sys.argv[1:])
