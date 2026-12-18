"""Reproduce the end review's projected endpoint prices from in-repo data.

Settles whether the 3-24 order gap between Lean's census/projectedBill route
and the review's retained projected prices is structural or a normalization
error.  Result: structural.  The review prices a class with the marked-role
coefficient table (rawMarkers firstFree, mark0), not with a count of templates
per size, and every one of the 5694 endpoint cells reproduces exactly.

g(u,t) is computed from the init_scale formula directly (as in u34_gap_all.py),
because unified_small.g cannot be imported here: it pulls deep_prefix.txt,
which is not archived in this repository.
"""
import csv, importlib.util
from fractions import Fraction as F
from pathlib import Path
import numpy as np

def init_scale(u, t):
    L = 1 << t
    return max(F(1), F(2048 * ((u * L + 2048) // 2049 - L // 2049), L * (u - 1))
                     if u * L > 1024 else F(0))

def g(u, t):
    return float(max(init_scale(u, h) for h in range(t, 46)))

def load_targets():
    spec = importlib.util.spec_from_file_location(
        'enddebit', 'Uniform2754ChainRepairPhysicalEndDebit.py')
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m.targets

def load_moments():
    mom = {}
    for f in [Path('high_extend_normmom.txt'), *sorted(Path('.').glob('pack_high_more*.txt'))]:
        for a in map(str.split, f.open()):
            mom[tuple(map(int, a[:3]))] = np.array(a[3:], float)
    return mom

def load_markers():
    marker = np.zeros((3, 78))
    for line in open('Uniform2754WorkerMark0FirstFree.txt'):
        t, e, c, k, *v = line.split()
        if int(t) == 15 and int(e) == -1 and int(c) < 3 and int(k) < 78:
            marker[int(c), int(k)] = float(v[0])
    return marker

def tail(mom, marker, u, q, t, m):
    x = mom[u, q, t] * g(u, t) ** np.arange(q + 1)
    return sum(marker[c, k] * x[k] * (2 * q / 2 ** min(11, 46 - t))
               * (2 if c + k >= 11 else 1) / 1024 ** c
               for c in range(3) for k in range(q + 1) if min(11, c + k) == m)

def main():
    targets, mom, marker = load_targets(), load_moments(), load_markers()
    rows = list(csv.DictReader(open('Uniform2754ChainRepairPhysicalCarrierStopEnd.csv')))
    ok = bad = 0
    worst = (0.0, None)
    for r in rows:
        u, q, t, m = int(r['width']), int(r['q']), int(r['t']), int(r['m'])
        pred = tail(mom, marker, u, q, t, m) * float(targets[int(t > 32), u, q])
        got = float(r['projected'])
        rel = abs(pred - got) / got if got else 0.0
        if rel < 1e-9:
            ok += 1
        else:
            bad += 1
            if rel > worst[0]:
                worst = (rel, (u, q, t, m, pred, got))
    print(f'cells {ok + bad}  reproduced {ok}  mismatched {bad}')
    if bad:
        print('worst', worst)

if __name__ == '__main__':
    main()
