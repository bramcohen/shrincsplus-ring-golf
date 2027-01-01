"""Reprice projected Window starts and check descending push evaluation."""
import argparse
from collections import Counter
from contextlib import redirect_stdout
from functools import cache
from hashlib import sha256
from math import ceil
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeMenuRows as menu
import Uniform2754WorkerThreeWalkBill2752 as bill


def projected():
    src = Path(bill.__file__).with_suffix('.cpp').read_text()

    def edit(old, new):
        nonlocal src
        assert src.count(old) == 1
        src = src.replace(old, new)

    # Input tags belong to {0,1}. The start map uses a two-entry z tag
    # index. Convert that index on read, or immediately at block seven.
    edit('Bound v = readBound();\n        if (b == 7)', '''w.tx *= 2;
        w.ty *= 2;
        if (b == 7) w.tz *= 2;
        Bound v = readBound();
        if (b == 7)''')
    edit('add(0, y, ty, young(b, n - y, y, ty, it->second), factor);',
         '''for (int z = 0; z <= n-y; ++z)
                  for (int h = 0; h < 2; ++h)
                    if (Bound v = it->second[z][h])
                      add(0, y, ty, refined(b, {k,x,y,z,tx,ty,2*h}), factor*v);''')
    edit('x, rem, t, tx, tr', 'x, rem, t ? 2 : 0, tx, tr')
    for tag in ('tx', 'ty', 'tr', 'tz'):
        assert '++'+tag+')' in src
        src = src.replace('++'+tag+')', tag+'+=2)')
    return src


def walk(q, stream):
    assert int(stream.readline().split()[0]) == q
    stream.seek(0)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'walk'
        subprocess.run(['c++', '-O3', '-std=c++20', '-I', HERE, '-x', 'c++', '-', '-o', exe],
                       input=projected(), text=True, check=True)
        rows = subprocess.check_output([exe], stdin=stream)
    pairs = [tuple(map(int, line.split())) for line in rows.splitlines()]

    def prices(data):
        return [ceil(bill.width_price(q, u, pair))
                for u, pair in zip(bill.WIDTHS, data, strict=True)]

    base, new = prices(bill.UPPER[q]), prices(pairs)
    assert all(a <= b for a, b in zip(base, new))
    print('walk', q, sum(base), sum(new), *new, sha256(rows).hexdigest())


def check_push(q, clock):
    results = []
    for descending in (False, True):
        calls = entries = 0

        def push(row, fees):
            nonlocal calls, entries
            calls += 1
            entries += len(row)
            return menu.push(q, row, fees, 170, False)

        @cache
        def cook(slot, far, cap):
            fees = menu.menu(slot, far, 2)
            levels = sorted(fees)

            @cache
            def visit(i, r):
                if r <= 0:
                    return menu.ONE
                if i < 0:
                    return {}
                h = levels[i]
                a = menu.code(q, slot, h, r)
                if a == 0:
                    return menu.ONE
                out = Counter()
                if a == 1:
                    for v in levels[:i+1]:
                        menu.add(out, push(visit(i, r-v), fees[v]),
                                 (menu.PRECISION * min(v, r) + r-1)//r)
                    return out
                assert a == 2
                top = min(q, (r+h-1)//h)
                for m in (range(top, -1, -1) if descending else range(top+1)):
                    if descending and m < top:
                        out = push(out, fees[h])
                    row = visit(i-1, r-m*h)
                    if not descending:
                        for _ in range(m):
                            row = push(row, fees[h])
                    menu.add(out, row, menu.split(m))
                return out

            answer = visit(len(levels)-1, cap)
            visit.cache_clear()
            return answer

        start = time.process_time()
        rows = []
        for d in range(4):
            for k in range(q+1):
                for mu in range(min(k, 8)+1):
                    for far, w in ((False, 512), (True, 256)):
                        cap = w-menu.window(q, 7-d, w)-2*q-k*((2 << d)-2)-mu*(2 << d)
                        rows.append(cook(d, far, cap))
        if clock:
            print('Python CPU s', time.process_time()-start, file=sys.stderr)
        results.append(rows)
        print('push', q, int(descending), cook.cache_info().misses, calls, entries)
    assert results[0] == results[1]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('q', type=int, nargs='?', default=6, choices=range(6, 29))
    parser.add_argument('--walk', action='store_true')
    parser.add_argument('--input', type=Path)
    parser.add_argument('--clock', action='store_true')
    args = parser.parse_args()
    assert __debug__
    if args.input:
        with args.input.open() as f:
            walk(args.q, f)
    elif args.walk:
        with tempfile.TemporaryFile(mode='w+', encoding='ascii') as f:
            with redirect_stdout(sys.stderr):
                bill.source.output(args.q, f)
            f.seek(0)
            walk(args.q, f)
    else:
        check_push(args.q, args.clock)
