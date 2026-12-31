"""Count shared pre-date applications and check the ordering certificate on a pilot."""
from collections import defaultdict
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
PLAN = ROOT/'src/Uniform2752InteriorBandPlan.lean'
MENU = ((), (4,), (2, 6), (1, 3, 7), (1, 2, 4, 8), (1, 2, 3, 6, 12))
WIDTH = (29, 8) + (5,)*10


def dimensions(selected):
    groups = defaultdict(list)
    cases = visits = mix = 0
    data = re.findall(r'\| ([012]), (\d+) => \((0x[0-9a-f]+), (0x[0-9a-f]+)\)', PLAN.read_text())
    assert len(data) == 75
    for k, q, a, b in data:
        k, q = int(k), int(q)
        for triple, raw in enumerate((a, b)):
            for j in range(5-k if triple else 1, 28):
                digit = int(raw, 16)//6**j % 6 if selected else 5
                prev = 0
                for e in [v for v in MENU[digit] if v < q]+[q]:
                    cases += 1
                    groups[k, q, e, prev].append(j//4)
                    prev = e
                    pending = 0
                    for t in reversed(range(11)):
                        local = 2*sum(j < i <= j+(2 if triple else 6) for i in range(4*t, 4*t+4))
                        flags = 4 if t == 10 else 2**min(t, 3)
                        visits += (1+pending+local)*flags*WIDTH[t]*WIDTH[t+1]
                        if t == j//4:
                            mix += 13*flags*WIDTH[t]
                            pending = 0
                        else:
                            pending += local
    prefix = shared = old = new = 0
    for starts in groups.values():
        for t in range(max(starts)):
            n = sum(t < h for h in starts)
            size = 2**min(t, 3)*WIDTH[t]*WIDTH[t+1]
            prefix += n
            shared += 1
            old += n*size
            new += size
    print('selected' if selected else 'fixed', cases, len(groups), prefix, shared,
          old, new, 9*visits+2*mix, 9*(old-new))


if __name__ == '__main__':
    dimensions(False)
    dimensions(True)


def pool(selected, loads, strict=False, bills=False):
    # Reuse the existing evaluator through the date block. Record the
    # injected vector there and check each earlier plain operator on input.
    from hashlib import sha256
    from inspect import getsource
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import Uniform2752InteriorBandTicks as ticks
    F = ticks.F
    from math import ceil
    if strict:
        import Uniform2754WorkerThreeInteriorCheap as cheap
        F.terminal = lambda g: cheap.terminal(g, False)
        blend = cheap.blend
    else:
        ticks.grid.S.sieve = lambda q, r: ticks.grid.table(q, False, False)[r]
        blend = F.J.mix
    pairs = defaultdict(lambda: [0, 0, 0])
    cases = defaultdict(list)
    for (u, q, j, branch), digit in ticks.load(PLAN):
        if q not in loads:
            continue
        prev = 0
        for e in ticks.frozen.caps(q, digit if selected else 5):
            cases[u, q, e, prev].append((j, bool(branch)))
            prev = e

    def plus(X, Y):
        if X is None:
            return Y
        assert X.keys() == Y.keys()
        return {f: tuple((a+b, c+d) for (a, c), (b, d) in zip(X[f], Y[f], strict=True))
                for f in X}

    def save(b, V):
        for f, row in V.items():
            for g, other in V.items():
                if f & g == f:
                    assert all(a <= b1 and c <= d for (a, c), (b1, d) in
                               zip(row, other, strict=True)), (key, j, branch, b, f, g)
        src[b] = plus(src.get(b), V)

    def common(b, f, mat):
        assert ops.setdefault(b, {}).setdefault(f, mat) == mat, (key, j, branch, b, f)

    source = getsource(F.value)
    for line, replacement in [
        ('            a = advance(plain, V, f)',
         '            if b < j//4: common(b, f, plain)\n            a = advance(plain, V, f)'),
        ('        V, Z = Y, next_changes',
         '        V, Z = Y, next_changes\n        if b == j//4: save(b, V)')]:
        assert source.count(line) == 1
        source = source.replace(line, replacement)
    env = dict(vars(F), save=save, common=common)
    exec(source, env)
    for key, group in cases.items():
        if not selected and key != (16, 22, 2, 1):
            continue
        u, q, e, prev = key
        src, ops = {}, {}
        separate = 0
        for j, branch in group:
            prices = F.P.rates(u, q, e, j, branch, cover_price=F.price)
            separate += env['value'](u, q, j, branch, e, prev, prices, blend=blend)
        V = None
        for b in reversed(range(max(src)+1)):
            if b < max(src):
                for f, M in ops[b].items():
                    for g, N in ops[b].items():
                        if f & g != f:
                            continue
                        for r, t in zip(M, N, strict=True):
                            big = {h: v for h, *v in t}
                            assert len(big) == len(t)
                            for h, *v in r:
                                assert all(x <= y for x, y in zip(v, big.get(h, [0]*6),
                                                                   strict=True)), (key, b, f, g)
                V = {f: F.rounded(F.advance(op, V, f)) for f, op in ops[b].items()}
            if b in src:
                V = plus(V, src[b])
        pooled = sum(a*b for a, (_, b) in zip(F.W.initial(u, q)[:F.CENTERS[0]], V[0], strict=True))
        assert 0 <= pooled <= separate
        digest = sha256(f'{pooled} {separate}\n'.encode()).hexdigest()
        print('group', *key, len(group), digest, *([pooled] if bills else []), flush=True)
        if strict:
            entry = pairs[q, u]
            entry[0] += len(group)
            entry[1] += pooled
            entry[2] += separate
    if strict:
        limits = {}
        text = (ROOT/'docs/reduction/InteriorJointClosure2752.md').read_text()
        table = text.split('The exact 75-entry integer table', 1)[1].split('| **Column sums**')[0]
        for line in table.splitlines():
            if line.startswith('| ') and line[2].isdigit():
                row = list(map(int, line.replace(',', '').strip('|').split('|')))
                for k in range(3):
                    limits[row[0], 16 << k] = row[1+2*k]
        assert len(limits) == 75 and sum(limits.values()) == 2220768243
        assert len(pairs) == len(set(loads))*3
        total = 0
        for (q, u), (n, x, y) in sorted(pairs.items()):
            weight = F.J.weights()[u, q]/(u**q * 2**200)
            px, py = ceil(weight*x), ceil(weight*y)
            assert px <= py <= limits[q, u]
            extra = [x, limits[q, u]//weight, weight.numerator, weight.denominator] if bills else []
            print('pair', q, u, n, px, py, limits[q, u], *extra)
            total += px
        print('ticks', total)


if __name__ == '__main__' and len(sys.argv) > 1:
    if sys.argv[1] == '--bills':
        pool(True, list(range(4, 29)), True, True)
    elif sys.argv[1] == '--pilot':
        pool(False, [22])
    elif sys.argv[1] == '--strict':
        pool(True, list(map(int, sys.argv[2:])) or list(range(4, 29)), True)
    else:
        pool(True, list(map(int, sys.argv[1:])))
