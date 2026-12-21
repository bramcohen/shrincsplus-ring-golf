"""Build tensor witnesses and sheet certificates for the rounded regular stages."""
import argparse
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

from terminal import emit, ranges, sheet, sheets
from vectors import TIERS, checked

TICK = 1 << 64
RESOLUTION = TICK << 10
UNIT = RESOLUTION**2


def ceil(x, y):
    return (x+y-1)//y


def part(s, goals, d, a):
    day = s+d+1
    cut = 8 if day <= 34 else 7
    need = goals[d] - a*((1 << (d+1)) - (1 << (9-cut)))
    if need <= 0:
        return {(0, 0): UNIT}

    def gap(j):
        return (1 << (9-j)) - (1 << (9-cut))

    def pay(g, j):
        u = min(TICK, ceil(gap(j)*TICK, g))
        cold = 1+(1 << j) if j else 1
        warm = 1 << (10-min(9, 44-day)+j)
        if j:
            warm += 1 << (10-min(10, 44-day)+j+1)
        return (u*cold*1024, u*warm)

    out = defaultdict(int)
    for j in range(cut):
        for i, v in enumerate(pay(need, j)):
            if j == 0 or need <= gap(j):
                out[1, i] += RESOLUTION*v
            else:
                for h in range(1, cut):
                    for l, w in enumerate(pay(need-gap(j), h)):
                        out[2, i+l] += v*w
    return out


def tensor_rows(q, s, goals):
    @lru_cache(None)
    def rates(d, a):
        return part(s, goals, d, a)

    def tensor(a, m):
        value = {(0, 0): 1}
        for d in range(4):
            if m & (1 << d):
                step = defaultdict(int)
                for (j, l), x in value.items():
                    for (r, u), y in rates(d, a+j).items():
                        step[j+r, l+u] += x*y
                value = step
            else:
                value = {k: UNIT*x for k, x in value.items()}
        return value

    rows = [defaultdict(int) for _ in range(152)]
    for a in range(q+1):
        for m in range(16):
            index = 16*a+m if a < 9 else 144+min(16, a)-9
            for key, x in tensor(a, m).items():
                if x < 0 or x >= 2**672:
                    raise ValueError((q, s, a, m, key))
                rows[index][key] = max(x, rows[index][key])
    return [sum(x << (672*(j*(j+1)//2+l)) for (j, l), x in r.items()) for r in rows]


def table(key, values):
    def tree(lo, hi):
        if lo+1 == hi:
            return hex(values[lo])
        mid = (lo+hi)//2
        return f'(if k<{mid} then {tree(lo, mid)}\n    else {tree(mid, hi)})'
    return f'def tensor{key} : Tensor := unpackTensor fun k => {tree(0, len(values))}'


def witness(q, s, goals):
    key = f'{q}B{s}'
    data = table(key, tensor_rows(q, s, goals))
    blocks = [f'def goals{key} : Goals := fun d => {goals}.getD d.val 0', data]
    args = f'{s} goals{key} tensor{key}'
    proof = ''
    for lo in range(0, q+1, 14):
        hi = min(q+1, lo+14)
        part_name = f'cover{key}From{lo}'
        blocks.append(f"""theorem {part_name} : Cover {args} {lo} {hi} :=
  audited (by decide +kernel)""")
        proof = f'({proof}.join {part_name})' if proof else part_name
    blocks.append(f"""theorem cover{key} : Cover {args} 0 {q+1} :=
  {proof}""")
    return '\n\n'.join(blocks)


def generate(folder, dest, tiers):
    dest.mkdir(exist_ok=True, parents=True)
    data = sheets(folder)
    inputs = [list(map(int, line.split())) for line in checked(folder, 'input.tsv')[5:]]
    goals = {q: v for q, *v in inputs}
    if set(goals) != set(TIERS) or any(len(v) != 8 for v in goals.values()):
        raise ValueError('unexpected goals')
    for q in tiers:
        for s in (32, 28):
            key = f'{q}B{s}'
            tensor = witness(q, s, goals[q][s-28:s-24])
            emit(dest, f'Proof{key}', ['Tensor'], tensor)
            fees = sheet(f'fee{key}', q, data[q, s, 0])
            emit(dest, f'Data{key}', ['Sheets'], fees)
            source = 'fee36' if s == 32 else f'fee{q}B32'
            imports = ['Terminal', 'Bill', f'Proof{key}', f'Data{key}']
            if s == 28:
                imports.append(f'Data{q}B32')
            f = f'banks.replay {q} {s//4} tensor{key} {source}'
            cuts = list(range(0, q+1, 6)) + [q+1]
            check = ranges(f'run{key}', f, f'fee{key}', cuts)
            check += f"""

theorem stage{key} (k h : Nat) (u : k+h ≤ {q}) :
    total (banks.tab {q} {s//4} goals{key} {source}) k h ≤ fee{key} k h :=
  Nat.le_trans (replayLe banks {s//4} cover{key} {source} k h u) (run{key}.bound u)
"""
            emit(dest, f'Check{key}', imports, check)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('dest', type=Path)
    parser.add_argument('tiers', type=int, choices=TIERS, nargs='*')
    args = parser.parse_args()
    generate(args.archive, args.dest, args.tiers or TIERS)
