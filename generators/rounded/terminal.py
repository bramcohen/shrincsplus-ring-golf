"""Generate checked terminal stages for the rounded archive."""
import argparse
from collections import defaultdict
from pathlib import Path

from vectors import BASE, NS, TIERS, checked

PREFIX = BASE + 'Round'
SPACE = NS + '.Coins.Rounded'


def emit(dest, name, imports, body):
    pre = ''.join(f'import {PREFIX}{i}\n' for i in imports)
    text = f"""{pre}
namespace {SPACE}
set_option maxHeartbeats 80000000
set_option maxRecDepth 24000
set_option Elab.async false

{body.strip()}

end {SPACE}
"""
    (dest / f'{PREFIX}{name}.lean').write_text(text)


def banks(folder):
    lines = ['def book : Nat → Nat → Nat → Nat']
    for line in checked(folder, 'grid.tsv'):
        b, k, d, _, *row = map(int, line.split())
        if not b:
            continue
        n = 144*(k+d+1)
        if len(row) != 16 or any(x < 0 or x >= 2**n for x in row):
            raise ValueError('invalid visit row')
        value = sum(x << (n*m) for m, x in enumerate(row))
        lines.append(f'  | {b},{k},{d} => {value:#x}')
    lines.extend(['  | _,_,_ => 0', '', 'def lane : Nat → Nat'])
    layouts = [0, 1, 1, 3, 8, 27, 84] + [4**i*280000//1048576 for i in range(7, 78)]
    ways = [1] + [0]*77
    for h in range(9):
        if max(ways) >= 2**208:
            raise ValueError('layout overflow')
        value = sum(x << (208*i) for i, x in enumerate(ways))
        lines.append(f'  | {h} => {value:#x}')
        ways = [sum(ways[i]*layouts[n-i] for i in range(n+1)) for n in range(78)]
    lines.extend(['  | _ => 0', '', 'def banks : Banks := ⟨book, lane⟩'])
    return '\n'.join(lines)


def sheets(folder):
    data = defaultdict(dict)
    for line in checked(folder, 'sheets.tsv'):
        q, b, m, k, h, x = map(int, line.split())
        t = data[q, b, m]
        if not (0 <= x < 2**52 and k >= 0 and h >= 0 and k+h <= q and (k, h) not in t):
            raise ValueError(line)
        t[k, h] = x
    keys = {(q, b, 0) for q in TIERS for b in (28, 32)}
    keys |= {(77, 36, 0)} | {(77, 40, m) for m in range(5)}
    if set(data) != keys:
        raise ValueError('unexpected sheet domain')
    return data


def sheet(name, q, t):
    def tree(lo, hi):
        if lo+1 == hi:
            return hex(sum(t[lo, h] << (52*h) for h in range(q-lo+1)))
        mid = (lo+hi)//2
        return f'(if k<{mid} then {tree(lo, mid)}\n    else {tree(mid, hi)})'
    return f'def {name} : Sheet := read42 fun k => if k < {q+1} then {tree(0, q+1)} else 0'


def ranges(name, source, target, cuts):
    blocks = []
    proof = ''
    for lo, hi in zip(cuts, cuts[1:]):
        part = f'{name}From{lo}'
        blocks.append(f"""theorem {part} : Interval ({source}) {target} {lo} {hi} :=
  checked (by decide +kernel)""")
        proof = f'({proof}.join {part})' if proof else part
    blocks.append(f"""theorem {name} : Interval ({source}) {target} 0 {cuts[-1]} :=
  {proof}""")
    return '\n\n'.join(blocks)


def generate(folder, dest):
    dest.mkdir(exist_ok=True, parents=True)
    (dest / f'{PREFIX}Upper.lean').write_text(f"""import {PREFIX}End
import {PREFIX}Link

namespace {SPACE}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

theorem upper40 : Integers.upper40 fee40 77 := convert40 fee40 stage40
theorem upper36 : Integers.upper36 fee40 fee36 77 := convert36 fee40 fee36 stage36

end {SPACE}
""")
    data = sheets(folder)
    names = [f'fee40m{m}' for m in range(5)]
    defs = [banks(folder)]
    defs += [sheet(n, 77, data[77, 40, m]) for m, n in enumerate(names)]
    defs.append('def fee40 := front ' + ' '.join(names))
    defs.append(sheet('fee36', 77, data[77, 36, 0]))
    emit(dest, 'Terminal', ['Sheets'], '\n\n'.join(defs))
    cuts = [0, 20, 30, 39, 47, 55, 63, 71, 78]
    modules = []
    for m, n in enumerate(names):
        modules.append(f'Back{m}')
        emit(dest, modules[-1], ['Terminal'],
             ranges(f'back{m}', f'banks.fast {m}', n, cuts))
    emit(dest, 'Next', ['Terminal'], ranges('next36', 'banks.go fee40 1', 'fee36', cuts))
    emit(dest, 'End', modules + ['Next'], """
theorem stage40 : ∀ i l, i+l ≤ 77 → ∀ m, m ≤ 4 → total (banks.back m) i l ≤ fee40 i l m :=
  frontLe banks 77 fee40m0 fee40m1 fee40m2 fee40m3 fee40m4 back0 back1 back2 back3 back4

theorem stage36 (i l : Nat) (h : i+l ≤ 77) : total (banks.next fee40) i l ≤ fee36 i l :=
  Nat.le_trans (goLe banks fee40 1 i l) (next36.bound h)

#print axioms stage40
#print axioms stage36
""")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('dest', type=Path)
    args = parser.parse_args()
    generate(args.archive, args.dest)
