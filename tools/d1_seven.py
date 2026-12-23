"""Generate kernel-checked D1 tables for load 28 and final date seven."""

import argparse
from functools import cache
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from d1_slices import (NAMESPACE, ceildiv, height_bank, masses, moves, outputs,
                       point, prices, single_bounds, single_module, words)


@cache
def tail(u, t, k, pending, marks, a):
    """Coefficient of a additional fresh draws, without the ordered draw count."""
    n = len(marks[0])
    if not 0 <= a <= 2 * (7 - t):
        return 0
    if t == 7:
        active, retired = next(outputs(marks, 3, 'old', k, n))
        masks = sorted(active + retired)
        key = 8 + sum(m << (4*i + 4) for i, m in enumerate(masks))
        price = prices(1).get(key, 0) if masks else 1 << 48
        return ((18 if pending else 4) * price) << (32-k)
    total = 0
    for h in range(n+1):
        for j in range(k-n+1):
            # Two free lanes admit every draw. Divide out (2)_1 = (2)_2 = 2.
            choices = moves(u, 2, 7, 0, t, k, 0, pending, 8, 7, j+h)
            for new, wait, add, _, test, z, d, _ in choices:
                if z and a >= add:
                    assert not add or z % 2 == 0
                    factor = comb(k-n, j) * (z // (2 if add else 1)) << (132-d)
                    for m in outputs(marks, t % 4, test, k, h):
                        total += factor * tail(u, t+1, new, wait, m, a-add)
    return total


def tables(u):
    cache_word = book = 0
    for k in range(31):
        for m in range(4):
            for a in range(3):
                x = tail(u, 6, k, m % 2, ((), (2,) if m >= 2 else ()), a)
                assert 0 <= x < 1 << 320
                cache_word |= x << ((12*k + 3*m + a)*320)
    for k in range(29):
        for m in ([0, 1, 2] if k <= 3 else [0, 2]):
            for a in range(5):
                x = tail(u, 5, k, m == 2, ((1,)*k if m == 1 else (), ()), a)
                assert 0 <= x < 1 << 448
                book |= x << ((15*k + 5*m + a)*448)
    return cache_word, book


def write(out, name, imports, body):
    header = ''.join(f'import {i}\n' for i in imports)
    text = f"""{header}
namespace {NAMESPACE}
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000000

{body}
end {NAMESPACE}
"""
    (out / (name + '.lean')).write_text(text)
    print(name, flush=True)


def modules(out, u):
    cache_word, book = tables(u)
    base = f'SliceSeven{u}'
    row = f'⟨{u},28,7⟩'
    c, b = f'sixData{u}', f'sevenData{u}'
    write(out, base, ['Uniform2754IncompleteD1SevenRows'],
          f'def {c} : Nat := 0x{cache_word:x}\n\ndef {b} : Nat := 0x{book:x}\n')
    imports = []
    for lo, hi in ((0, 10), (10, 18), (18, 25), (25, 31)):
        name = f'{base}Rows{lo}'
        imports.append(name)
        pieces = []
        for j in range(lo, hi):
            tests = f'sixRowOK {row} {c} {j} = true'
            if j <= 28:
                tests += f' ∧\n    sevenRowOK {row} {c} {b} {j} = true'
            lemma = f'checked{u}Row{j}'
            pieces.append(f'theorem {lemma} : {tests} := by decide +kernel\n#print axioms {lemma}\n')
        write(out, name, [base], '\n'.join(pieces))
    six = '\n'.join(f'    · exact checked{u}Row{j}' + ('.1' if j <= 28 else '') for j in range(31))
    seven = '\n'.join(f'  · exact checked{u}Row{j}.2' for j in range(29))
    write(out, base+'Book', imports, f"""theorem ready{u}Seven : SevenReady {row} (sevenEntry {b}) := by
  have ok : sixReady {row} {c} := by
    intro j hj
    interval_cases j
{six}
  apply sevenRows ok
  intro j hj
  change j ≤ 28 at hj
  interval_cases j
{seven}

#print axioms ready{u}Seven
""")


def price_word(u):
    q = 28
    totals = [0] * (q+1)
    rate = point(u, 5, 1024, True) * point(u, 5, 1023, True)
    for c, row in enumerate(masses(u, q, list(words()))):
        for k, seed in enumerate(row):
            if not seed:
                continue
            x = seed * factorial(q-c) << (28-k)
            if k:
                for j in range(k+1):
                    marks = ((1,)*j if j == k and j <= 3 else (), ())
                    for a in range(min(4, q-c)+1):
                        y = tail(u, 5, j, False, marks, a)
                        totals[c+a] += x * comb(k, j) * y << 96
            for a in range(min(4, q-c-2)+1):
                y = tail(u, 5, k, True, ((), ()), a)
                totals[c+2+a] += x * rate * y
    caps = [ceildiv(v, factorial(q-b)*factorial(q) << 470)
            for b, v in enumerate(totals)]
    assert caps[0] == 0 and max(caps) < 1 << 272
    return sum(v << (272*b) for b, v in enumerate(caps))


def price_modules(out, u):
    prices = price_word(u)
    base = f'SliceSeven{u}'
    parts, checks = [], []
    for lo in range(0, 29, 6):
        n = min(6, 29-lo)
        part = f'table{u}SevenFrom{lo}'
        parts.append(f"""theorem {part} : ∀ c : Fin {n}, ∀ h : Fin 4,
    sevenPrice ⟨{u},28,7⟩ (sevenEntry sevenData{u}) 640 (c.val+{lo},h.val) =
      singleCap priceWord{u}Seven (c.val+{lo},h.val) := by decide +kernel
""")
        checks.extend(f'  · exact {part} {i}' for i in range(n))
    lemmas = '\n'.join(parts)
    cases = '\n'.join(checks)
    write(out, base+'Prices', [base, 'Uniform2754IncompleteD1SingleProfile'],
          f"""open _root_.Uniform2754.D1.Fresh (singleCap)
def priceWord{u}Seven : Nat := 0x{prices:x}

{lemmas}\ntheorem table{u}Seven : ∀ c : Fin 29, ∀ h : Fin 4,
    sevenPrice ⟨{u},28,7⟩ (sevenEntry sevenData{u}) 640 (c.val,h.val) =
      singleCap priceWord{u}Seven (c.val,h.val) := by
  intro c
  fin_cases c
{cases}

#print axioms table{u}Seven
""")
    name = base+'Moments'
    source = single_module((16, 32, 64).index(u), range(4, 29), 7, prices)
    source = source.replace('tools/d1_slices.py', 'tools/d1_seven.py')
    (out / f'{name}.lean').write_text(source)
    print(name, flush=True)


def bridges(out):
    widths = (16, 32, 64)
    write(out, 'SliceSeventhTable', [f'SliceSeven{u}Prices' for u in widths],
          """def seventhData (u : ℕ) :=
  if u = 16 then priceWord16Seven else if u = 32 then priceWord32Seven else priceWord64Seven
""")
    source = height_bank(7, 'seventh', 'SliceSeventhTable',
                         lambda u: f'SliceSeven{u}Moments', 'tools/d1_seven.py OUT all')
    (out / 'SliceSeventhBank.lean').write_text(source)
    print('SliceSeventhBank', flush=True)
    imports = ['SliceSeventhTable', 'Uniform2754IncompleteD1SevenAnchor']
    imports += [f'SliceSeven{u}Book' for u in widths]
    cases = '\n'.join(f"""  · exact check (u:={u}) (by decide) ready{u}Seven table{u}Seven"""
                      for u in widths)
    write(out, 'SliceSeventhAnchor', imports, f"""open Finset
open _root_.Uniform2754.D1.Fresh (singleCap classPairs)

theorem seventhPrices {{u q : ℕ}} (hu : u = 16 ∨ u = 32 ∨ u = 64) (le : q ≤ 28)
    (z : ℕ × ℕ) (hz : z ∈ classPairs q) :
    anchorCost rankPrice ⟨u,28,7⟩ z ≤ (singleCap (seventhData u) z : ℚ) / 2^256 := by
  obtain ⟨hc,hh⟩ := mem_product.mp (mem_filter.mp hz).1
  have c := mem_range.mp hc
  have check {{u : ℕ}} {{book : SevenBook}} (h : u = 16 ∨ u = 32 ∨ u = 64)
      (ok : SevenReady ⟨u,28,7⟩ book)
      (table : ∀ i : Fin 29, ∀ j : Fin 4,
        sevenPrice ⟨u,28,7⟩ book 640 (i.val,j.val) = singleCap (seventhData u) (i.val,j.val)) :
      anchorCost rankPrice ⟨u,28,7⟩ z ≤ (singleCap (seventhData u) z : ℚ) / 2^256 := by
    have eq : sevenPrice ⟨u,28,7⟩ book 640 z = singleCap (seventhData u) z :=
      table ⟨z.1,by omega⟩ ⟨z.2,mem_range.mp hh⟩
    rw [←eq]
    exact sevenChecked h (by decide) ok z (by omega)
  rcases hu with rfl|rfl|rfl
{cases}

#print axioms seventhPrices
""")
    (out / 'SliceSeventhBounds.lean').write_text(single_bounds('seventh', 7))
    print('SliceSeventhBounds', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('width', choices=('16', '32', '64', 'all'))
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for width in ((16, 32, 64) if args.width == 'all' else (int(args.width),)):
        modules(args.out, width)
        price_modules(args.out, width)
    if args.width == 'all':
        bridges(args.out)
