"""Compare two role schedules on restricted direct histories in each cell."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import importlib.util
import sys
import tempfile

spec = importlib.util.spec_from_file_location('six', Path(__file__).with_name('three_grid_six.py'))
F = importlib.util.module_from_spec(spec)
spec.loader.exec_module(F)
R, P, B = F.R, F.P, F.P.shapes
N = 7


@cache
def proposed(s, lag):
    g = B.near(s)
    out = Counter({0: Q(1 << max(0, g-lag))})
    for active in (Q(4 if s else 2, 1024), Q(2, 1024), Q(1 << g, 512)):
        for count, weight in list(out.items()):
            out[count+1] += active*weight
    return out


def restart(i, j, k):
    flags = ''
    for e in range(1, 4-j%4):
        extra = bool(B.needed(i+4, j, e))
        assert any(B.eligible_s(i+4, j, s, k, atom)
                   for atom in B.SHAPES if atom[0] == e and (atom[1] is not None) == extra
                   for s in range(3))
        flags += 'E' if extra else 'R'
    return flags or '–'


def row(worker, i):
    assert 0 <= i <= 24
    for j in range(3, 28):
        for k in range(3):
            if not B.active(j, k):
                continue
            base = R.prefix(j, k, i, limit=N)
            book = P.rows.read_interior(P.rows.WORD[i], j, k)/2**32
            def price(roles):
                return float(sum(F.six(worker, N, base, j, s, roles) for s in range(3)
                                 if B.eligible_s(i+4, j, s, k, (0, None))))
            print(i, j, k, book, price(R.roles), price(proposed), flush=True)


def report(lines):
    rows = {}
    for line in lines:
        i, j, k, booking, before, after = line.split()
        key = int(i), int(j), int(k)
        assert key not in rows
        rows[key] = float(booking), float(before), float(after)
    assert len(rows) == 1800
    print('| Row | Booked | Before | After | Booked − after |')
    print('|---:|---:|---:|---:|---:|')
    for i in range(25):
        values = [v for key, v in rows.items() if key[0] == i]
        assert len(values) == 72
        b, x, y = map(sum, zip(*values))
        print(f'| {i} | {b:.9g} | {x:.9g} | {y:.9g} | {b-y:.9g} |')
    for (i, j, k), (b, x, y) in sorted(rows.items()):
        if (j, k) == (3, 2):
            print(f'\n## Row {i}\n')
            print('| Date | Width | Restart | Booked | Before | After | Booked − after |')
            print('|---:|---:|:---|---:|---:|---:|---:|')
        assert B.active(j, k)
        assert b == P.rows.read_interior(P.rows.WORD[i], j, k)/2**32
        print(f'| {j} | {16<<k} | {restart(i,j,k)} | {b:.9g} | {x:.9g} | {y:.9g} | {b-y:.9g} |')


if __name__ == '__main__':
    if sys.argv[1:] == ['--report']:
        report(sys.stdin)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            exe, fw = str(Path(tmp)/'words'), str(Path(tmp)/'forward')
            P.M.compile_words(exe)
            R.compile_forward(fw)
            R.check(fw)
            with P.M.processor(exe) as R.H.worker, P.M.processor(fw) as worker:
                R.init(worker, N)
                for i in (map(int, sys.argv[1:]) if sys.argv[1:] else range(25)):
                    row(worker, i)
