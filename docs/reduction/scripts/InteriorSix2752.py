"""Count coefficient products in the exact first-admission recurrence."""
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
PLAN = HERE.parents[2]/'src/Uniform2752InteriorBandPlan.lean'
width = [29, 8]+[5]*10


def order_cost():
    from runpy import run_path
    menu = run_path(str(HERE/'InteriorPool2752.py'))['MENU']
    groups = defaultdict(list)
    pattern = r'\| ([012]), (\d+) => \((0x[0-9a-f]+), (0x[0-9a-f]+)\)'
    for k, q, a, b in re.findall(pattern, PLAN.read_text()):
        q = int(q)
        for triple, raw in enumerate((a, b)):
            for j in range(5-int(k) if triple else 1, 28):
                endpoints = menu[int(raw, 16)//6**j % 6]
                prev = 0
                for e in [v for v in endpoints if v < q]+[q]:
                    groups[k, q, e, prev].append(j//4)
                    prev = e
    inj = matrix = additions = 0
    for starts in groups.values():
        for t in starts:
            bits = min(t, 3)
            inj += bits*(2**bits)*width[t]
            if t < max(starts):
                additions += 2*(2**bits)*width[t]
        additions += (starts.count(max(starts))-1)*2*(2**min(3, max(starts)))*width[max(starts)]
        for t in range(max(starts)):
            bits = min(t, 3)
            matrix += 3*bits*(2**bits)*width[t]*width[t+1]
    print('order checks and source additions', inj, matrix, additions)
    visits = 42648496-5050800+410972
    total = visits*6+4041635*2
    print('pooled dense visits products saved', visits, total, 391919734-total)


def six(op, V, f):
    left = V[2*f % 8]
    right = V.get((2*f+1) % 8, left)
    out = []
    for row in op:
        full = over = 0
        for h, a, b, t, x, y, z in row:
            l, p = left[h]
            r, s = right[h]
            if l == r:
                new = (x+y+z)*l
                full += (a+b+t)*l+new
            elif l < r:
                new = x*l+(y+z)*r
                full += a*l+(b+t)*r+new
            else:
                new = (x+z)*l+y*r
                full += (a+t)*l+b*r+new
            if p == s:
                over += (a+b+t)*p+new
            elif p < s:
                over += a*p+(b+t)*s+new
            else:
                over += (a+t)*p+b*s+new
        out.append((full, over))
    return tuple(out)


def pilot(q, clock):
    sys.path.insert(0, str(HERE))
    import Uniform2754WorkerThreeInteriorCheap as C
    F = C.F
    base = F.advance
    stats = Counter()

    def weighted(a, b, t, l, r):
        stats['terms'] += 1
        stats['raw'] += int(a*l != 0)+int(b*r != 0)+int(t*max(l, r) != 0)
        if l == r:
            stats['equal'] += 1
            ans = (a+b+t)*l
            stats['merged'] += int(ans != 0)
        else:
            if l < r:
                b += t
            else:
                a += t
            ans = a*l+b*r
            stats['merged'] += int(a*l != 0)+int(b*r != 0)
        return ans

    def alternative(op, V, f):
        left = V[2*f % 8]
        right = V.get((2*f+1) % 8, left)
        out = []
        for row in op:
            full = over = 0
            for h, a, b, t, x, y, z in row:
                l, p = left[h]
                r, s = right[h]
                new = weighted(x, y, z, l, r)
                full += weighted(a, b, t, l, r)+new
                over += weighted(a, b, t, p, s)+new
            out.append((full, over))
        assert tuple(out) == base(op, V, f)
        return tuple(out)

    from time import process_time_ns
    times = Counter()

    def measured(op, V, f):
        times['calls'] += 1
        order = (base, six) if times['calls'] % 2 else (six, base)
        start = process_time_ns()
        a = order[0](op, V, f)
        mid = process_time_ns()
        b = order[1](op, V, f)
        end = process_time_ns()
        assert a == b
        times[order[0].__name__] += mid-start
        times[order[1].__name__] += end-mid
        return a

    F.terminal = lambda g: C.terminal(g, False)
    F.advance = measured if clock else alternative
    for (u, n, j, branch), digit in C.T.load(PLAN):
        if n == q and u == 16:
            prev = 0
            for e in C.T.frozen.caps(q, digit):
                p = F.P.rates(u, q, e, j, bool(branch), cover_price=F.price)
                F.value(u, q, j, bool(branch), e, prev, p, blend=C.blend)
                stats['cases'] += 1
                prev = e
    print('strict', q, sorted(stats.items()))
    F.advance = base
    if clock:
        print('process CPU ns', q, sorted(times.items()), file=sys.stderr)


if __name__ == '__main__':
    order_cost()
    for load in sys.argv[1:]:
        if load != '--clock':
            pilot(int(load), '--clock' in sys.argv)
