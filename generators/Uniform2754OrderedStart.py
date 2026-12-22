"""Generate the Deep Start cell ticks and the 129 load checks."""

import argparse
import csv
from pathlib import Path

HEADER = """import Uniform2754OrderedDeepTicks

namespace Uniform2754.PriceBridge.Deep.Start
open Finset
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 20000

def row : ℕ → ℕ → ℕ
"""

TAIL = """  | _, _ => 0

def ticks (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  (row k.val n >>> (32*(9*j+m.val))) % 2^32

def bill (k : Fin 3) (n : ℕ) :=
  ∑ j : Fin 44, if j.val < 26 then (∑ m, ticks k n j.val m) + 1 else 0

def stop (k : Fin 3) := if k = 0 then 69 else if k = 1 then 73 else 74

theorem checked : ∀ k : Fin 3, ∀ i : Fin 98,
    28 < i.val+1 → i.val+1 < stop k →
    bill k (i.val+1) = (schedule k.val (i.val+1)).start := by
  decide +kernel

#print axioms checked
end Uniform2754.PriceBridge.Deep.Start
"""


def source(path):
    rows = {}
    with path.open() as f:
        for line in csv.reader(f):
            k, n, *cells = map(int, line)
            if (k, n) in rows or len(cells) != 26*9 or any(not 0 <= x < 2**32 for x in cells):
                raise ValueError(f'Invalid row {k}, {n}')
            rows[k, n] = sum(x << (32*i) for i, x in enumerate(cells))
    if rows.keys() != {(k, n) for k, end in enumerate((69, 73, 74)) for n in range(29, end)}:
        raise ValueError('Expected all active loads')
    return HEADER + ''.join(f'  | {k}, {n} => 0x{x:x}\n' for (k, n), x in sorted(rows.items())) + TAIL


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    module = 'Uniform2754OrderedStartTicks'
    (args.out / (module+'.lean')).write_text(source(args.data))
    print(module)
