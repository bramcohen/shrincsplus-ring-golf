"""Compare the two transition orders for every first-age query and last age."""
from pathlib import Path
import runpy

model = runpy.run_path(str(Path(__file__).with_name('MinimalReplay2752.py')))
arcs = model['arcs']


def suffix(z):
    states = {}
    full = work = 0
    for l in reversed(range(len(arcs))):
        lo, hi, age, _ = arcs[l]
        priors = [0] + [h+1 for a, h, _, _ in arcs[:l] if a < lo and h < hi]
        for used in [False, True]:
            buckets = [[0, 0, 0] for _ in range(129)]
            for j, (a, b, k, _) in enumerate(arcs):
                if j <= l or a <= lo or b <= hi or (used and k == 0):
                    continue
                after = states[j, hi+1, used or k == 0]
                work += 1
                full += sum(p <= a for p in priors)
                for e, v in enumerate(after):
                    buckets[a][min(k, e)] += v << (72*(129+max(a-hi, 0)))
            acc = [0, 0, 0]
            if (age+1 if hi == 128 else 0) == z:
                acc[2] = 1 << (72*(128-hi))
            for p in reversed(range(129)):
                acc = [x+y for x, y in zip(acc, buckets[p])]
                if p in priors:
                    states[l, p, used] = acc
    roots = [[0, 0, 0] for _ in range(7)]
    if z == 0:
        roots[0][2] = 1 << (72*128)
    for j, (a, _, k, _) in enumerate(arcs):
        first = k+1 if a == 0 else 0
        for e, v in enumerate(states[j, 0, k == 0]):
            roots[first][min(k, e)] += v << (72*(129+a))
    assert roots == model['roots'](z)
    return full, work


print([suffix(z) for z in range(7)])
