"""Emit src/Uniform2754HighEndpointTicks.lean from the review's published endpoint tick tables.

Run from the repository root (standard library only):

    python3 generators/Uniform2754HighEndpointTicks.py

Inputs, all under data/:
* Uniform2754ChainRepairPhysicalCarrierStopEnd.csv: the `usedTicks` column, the one that
  `Uniform2754HighEndpointPrices.py` reads.  Index map as in that generator: width index
  k = 0, 1, 2 for width u = 16, 32, 64; load n = q; date j = t - 1; class m = min(size, 11) - 3.
* Uniform2754ChainRepairPhysicalEndDebit.csv: the physical, ordered and projected reserve
  ticks per (part, width, q), the 1,886,773-tick reserve of
  docs/archive/Uniform2754ChainRepairPhysicalEndReview.md.
* Uniform2754ChainRepairPhysicalEndGuardBill.csv: the dates 37-44 guard prices `used`, booked
  as 1 + ceil(used * 1025 * 1024) ticks (Lean dates 36-43, class m = size - 3).
* Uniform2754ChainRepairPhysicalEndGuardDebit.csv: the guard's additional physical and ordered
  exception ticks per (width, q).
* alias29_high_totals.csv: the old ledger columns kept beside the replacement: `7-10 at 34-36`,
  `large and gap 34-40` and `gap 27` .. `gap 33`, on the 32 endpoint loads.

Every cell appears once in each CSV (asserted), so the tables agree with the `Counter +=`
aggregation of `Uniform2754HighEndpointPrices.py`.  Only the per-cell ticks are stored, as nested
lists with trailing zeros dropped; the lookups, the relaxed price, the weight cancellation and
both totals are Lean definitions and proofs.  An optional output path may be given.
"""
import csv, math, sys
from fractions import Fraction

END = 'data/Uniform2754ChainRepairPhysicalCarrierStopEnd.csv'
RES = 'data/Uniform2754ChainRepairPhysicalEndDebit.csv'
GBILL = 'data/Uniform2754ChainRepairPhysicalEndGuardBill.csv'
GDEBIT = 'data/Uniform2754ChainRepairPhysicalEndGuardDebit.csv'
OLD = 'data/alias29_high_totals.csv'
OUT = sys.argv[1] if len(sys.argv) > 1 else 'src/Uniform2754HighEndpointTicks.lean'

W = {16: 0, 32: 1, 64: 2}

T = {}
for r in csv.DictReader(open(END, newline='')):
    k, n, j, m = W[int(r['width'])], int(r['q']), int(r['t']) - 1, min(int(r['m']), 11) - 3
    assert (k, n, j, m) not in T, (k, n, j, m)
    T[k, n, j, m] = int(r['usedTicks'])
    assert T[k, n, j, m] >= 1
assert all(0 <= k <= 2 and 29 <= n <= 77 and 26 <= j <= 35 and 0 <= m <= 8 for k, n, j, m in T)

R = {}
for r in csv.DictReader(open(RES, newline='')):
    p, k, n = int(r['part']), W[int(r['width'])], int(r['q'])
    assert (p, k, n) not in R, (p, k, n)
    R[p, k, n] = [int(r['physical']), int(r['ordered']), int(r['projected'])]
assert all(0 <= p <= 1 and 0 <= k <= 2 and 29 <= n <= 77 for p, k, n in R)

G = {}
for r in csv.DictReader(open(GBILL, newline='')):
    k, n, j, m = W[int(r['width'])], int(r['q']), int(r['t']) - 1, int(r['m']) - 3
    assert (k, n, j, m) not in G, (k, n, j, m)
    G[k, n, j, m] = 1 + math.ceil(Fraction(r['used']) * 1025 * 1024)
assert all(0 <= k <= 2 and 29 <= n <= 77 and 36 <= j <= 43 and 0 <= m <= 7 for k, n, j, m in G)

D = {}
for r in csv.DictReader(open(GDEBIT, newline='')):
    k, n = W[int(r['width'])], int(r['q'])
    assert (k, n) not in D, (k, n)
    D[k, n] = [int(r['additionalPhysical']), int(r['additionalOrdered'])]

OLDCOLS = ['7\u201310 at 34\u201336', 'large and gap 34\u201340'] + ['gap %d' % t for t in range(27, 34)]
O, EP = {}, {0: [], 1: [], 2: []}
for r in csv.DictReader(open(OLD, newline='', encoding='utf-8')):
    k, n = W[int(r['width'])], int(r['q'])
    vals = [int(r[c]) for c in OLDCOLS]
    if r['role'] == 'early':
        assert not any(vals), (k, n)
        continue
    assert (k, n) not in O, (k, n)
    O[k, n] = vals
    EP[k].append(n)
assert all(sorted({n for kk, n, j, m in G if kk == k}) == sorted(EP[k]) for k in range(3))
assert all(sorted(n for kk, n in D if kk == k) == sorted(EP[k]) for k in range(3))


def trim(xs, z):
    while xs and xs[-1] == z:
        xs.pop()
    return xs


def show(x):
    return '[' + ','.join(show(y) for y in x) + ']' if isinstance(x, list) else str(x)


def row(k, n, j):
    return trim([T.get((k, n, j, m), 0) for m in range(9)], 0)


blocks = []
for k in range(3):
    loads = trim([trim([row(k, n, j) for j in range(26, 36)], []) for n in range(29, 78)], [])
    blocks.append('  -- width index %d\n  [' % k + ',\n   '.join(show(l) for l in loads) + ']')

rblocks = []
for p in range(2):
    widths = [show(trim([trim(R.get((p, k, n), []), 0) for n in range(29, 78)], []))
              for k in range(3)]
    rblocks.append('  -- part %d\n  [' % p + ',\n   '.join(widths) + ']')

gblocks = []
for k in range(3):
    loads = trim([trim([trim([G.get((k, n, j, m), 0) for m in range(8)], 0) for j in range(36, 44)], [])
                  for n in range(29, 78)], [])
    gblocks.append('  -- width index %d\n  [' % k + ',\n   '.join(show(l) for l in loads) + ']')

dtable = ',\n  '.join(show(trim([trim(D.get((k, n), []), 0) for n in range(29, 78)], [])) for k in range(3))
otable = ',\n  '.join(show(trim([trim(O.get((k, n), []), 0) for n in range(29, 78)], [])) for k in range(3))
eptable = show([sorted(EP[k]) for k in range(3)])

TEMPLATE = r'''/-
The D1 endpoint tick ledger: `EndTable`.

Generated by `generators/Uniform2754HighEndpointTicks.py` from five published tables:
* the `usedTicks` column of `data/Uniform2754ChainRepairPhysicalCarrierStopEnd.csv`, the column
  that `generators/Uniform2754HighEndpointPrices.py` reads (`ticksTable`, @@CELLS@@ cells);
* the physical, ordered and projected reserve columns of
  `data/Uniform2754ChainRepairPhysicalEndDebit.csv` (`reserveTable`, @@RROWS@@ rows);
* the dates 37-44 guard prices of `data/Uniform2754ChainRepairPhysicalEndGuardBill.csv`, booked as
  `1 + ceil(used * 1025 * 1024)` ticks (`guardTable`, @@GCELLS@@ cells, Lean dates 36-43);
* the guard exceptions of `data/Uniform2754ChainRepairPhysicalEndGuardDebit.csv`
  (`guardDebitTable`, physical and ordered, @@GDROWS@@ loads);
* the old ledger columns `7-10 at 34-36`, `large and gap 34-40` and `gap 27` .. `gap 33` of
  `data/alias29_high_totals.csv` on the @@EPS@@ endpoint loads (`oldTable`, columns `i = 0 .. 8`).
Index map, as in `Uniform2754HighEndpointPrices.py`: width index `k = 0, 1, 2` is width
`u = 16, 32, 64`; load `n` is the review's `q`; date `j = t - 1`; class `m = min(size, 11) - 3`;
reserve part `p` and column `i = 0, 1, 2` (physical, ordered, projected).

What is closed form and what is data.  Every definition and proof here except the literal
tables is closed form, and none of them depend on what the tables hold:
* `endRow`, `endTicks`, `reserveRow`, `reserveTicks`, `guardRow`, `guardTicks`, `guardDebit`,
  `oldRow`, `oldTicks`: guarded lookups; out-of-range indices read as `[]` or 0;
* `endPrice w k n j m = endTicks k n j m / (2^20 * w)`, the relaxed price of
  `Uniform2754HighEndpointPrices.py`;
* `rowPrice`: the weight cancels for any `w ≠ 0`; the proof never unfolds `endTicks`;
* `endTotal`, `fineTotal`, `coarseTotal`, `reserveTotal`, `guardTotal`, `guardExceptions`,
  `guardWithExceptions`, `oldGapTotal`: the kernel sums the tables.
The per-cell ticks are `1 + ceil(used * 1025 * 1024)` with `used = min(projected, ordered)`.
The review's ordered price `O` is not transcribed in Lean (see
`Uniform2754HighEndpointLink.lean`, `OrderedSound`), and it chooses 2,433 of the 5,694 cells.
So the ticks stay data until `O` is formalised.

No `sorry`.
-/
import Mathlib

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Forest.Physical.EndTable
open Finset

/-- The review's retained ticks, indexed `[k][n - 29][j - 26][m]`, trailing zeros dropped. -/
def ticksTable : List (List (List (List ℕ))) := [
@@TABLE@@]

/-- The stored classes of row `(k, n, j)`; `[]` when the review keeps no row there. -/
def endRow (k n j : ℕ) : List ℕ :=
  if n < 29 ∨ j < 26 then [] else ((ticksTable.getD k []).getD (n - 29) []).getD (j - 26) []

/-- The ticks of cell `(k, n, j, m)`, where `n` is the load and `j` is the date. -/
def endTicks (k n j m : ℕ) : ℕ := (endRow k n j).getD m 0

/-- The relaxed endpoint price at weight `w`: booked ticks over `2^20 · w`. -/
def endPrice (w : ℚ) (k n j m : ℕ) : ℚ := (endTicks k n j m : ℚ) / (2 ^ 20 * w)

/-- The tick total of row `(k, n, j)` over the nine classes. -/
def rowTotal (k n j : ℕ) : ℕ := ∑ m ∈ range 9, endTicks k n j m

/-- The endpoint block: widths 0 to 2, loads 29 to 77, dates 26 to 35. -/
def cells : Finset (ℕ × ℕ × ℕ) := Icc 0 2 ×ˢ Icc 29 77 ×ˢ Icc 26 35

/-- **The weight cancels.**  For a nonzero weight, a priced row comes to its tick total. -/
theorem rowPrice {w : ℚ} (hW : w ≠ 0) (k n j : ℕ) :
    w * ∑ m : Fin 9, endPrice w k n j m.val = (rowTotal k n j : ℚ) / 2 ^ 20 := by
  rw [rowTotal, Nat.cast_sum, sum_div, ← Fin.sum_univ_eq_sum_range, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [endPrice]
  field_simp

/-- **The endpoint tick total.** -/
theorem endTotal : ∑ c ∈ cells, rowTotal c.1 c.2.1 c.2.2 = @@TOTAL@@ := by
  decide +kernel

/-- The fine grouping: dates 26 to 31. -/
def fineCells : Finset (ℕ × ℕ × ℕ) := Icc 0 2 ×ˢ Icc 29 77 ×ˢ Icc 26 31

/-- The coarse grouping: dates 32 to 35. -/
def coarseCells : Finset (ℕ × ℕ × ℕ) := Icc 0 2 ×ˢ Icc 29 77 ×ˢ Icc 32 35

theorem fineTotal : ∑ c ∈ fineCells, rowTotal c.1 c.2.1 c.2.2 = @@FTOTAL@@ := by
  decide +kernel

theorem coarseTotal : ∑ c ∈ coarseCells, rowTotal c.1 c.2.1 c.2.2 = @@CTOTAL@@ := by
  decide +kernel

/-- **The weight cancels**, one cell at a time. -/
theorem weightCancel {w : ℚ} (hW : w ≠ 0) (k n j m : ℕ) :
    w * endPrice w k n j m = (endTicks k n j m : ℚ) / 2 ^ 20 := by
  simp only [endPrice]
  field_simp

theorem endPrice_nonneg {w : ℚ} (hW : 0 ≤ w) (k n j m : ℕ) : 0 ≤ endPrice w k n j m := by
  unfold endPrice
  positivity

/-- The review's reserve ticks, indexed `[p][k][n - 29][i]`, trailing zeros dropped. -/
def reserveTable : List (List (List (List ℕ))) := [
@@RTABLE@@]

/-- The reserve columns of part `p`, width `k`, load `n`; `[]` when none are booked. -/
def reserveRow (p k n : ℕ) : List ℕ :=
  if n < 29 then [] else ((reserveTable.getD p []).getD k []).getD (n - 29) []

/-- Reserve column `i` (0 physical, 1 ordered, 2 projected) of part `p`, width `k`, load `n`. -/
def reserveTicks (p k n i : ℕ) : ℕ := (reserveRow p k n).getD i 0

/-- The reserve block: parts 0 and 1, widths 0 to 2, loads 29 to 77. -/
def reserveCells : Finset (ℕ × ℕ × ℕ) := Icc 0 1 ×ˢ Icc 0 2 ×ˢ Icc 29 77

/-- **The reserve tick total.** -/
theorem reserveTotal :
    ∑ x ∈ reserveCells, ∑ i ∈ range 3, reserveTicks x.1 x.2.1 x.2.2 i = @@RTOTAL@@ := by
  decide +kernel

/-- The 32 endpoint loads of each width, the loads that carry guard and old-column rows. -/
def endpointLoads (k : ℕ) : List ℕ := (@@EPTABLE@@ : List (List ℕ)).getD k []

/-- The guard ticks for dates 37-44, indexed `[k][n - 29][j - 36][m]`, trailing zeros dropped. -/
def guardTable : List (List (List (List ℕ))) := [
@@GTABLE@@]

/-- The stored guard classes of row `(k, n, j)`, Lean dates `j = 36 .. 43`. -/
def guardRow (k n j : ℕ) : List ℕ :=
  if n < 29 ∨ j < 36 then [] else ((guardTable.getD k []).getD (n - 29) []).getD (j - 36) []

/-- The guard ticks of cell `(k, n, j, m)`, class `m` being size `m + 3` (sizes 3 to 10). -/
def guardTicks (k n j m : ℕ) : ℕ := (guardRow k n j).getD m 0

/-- The guard tick total of row `(k, n, j)` over the eight classes. -/
def guardRowTotal (k n j : ℕ) : ℕ := ∑ m ∈ range 8, guardTicks k n j m

/-- The guard block: widths 0 to 2, loads 29 to 77, dates 36 to 43. -/
def guardCells : Finset (ℕ × ℕ × ℕ) := Icc 0 2 ×ˢ Icc 29 77 ×ˢ Icc 36 43

theorem guardTotal : ∑ c ∈ guardCells, guardRowTotal c.1 c.2.1 c.2.2 = @@GTOTAL@@ := by
  decide +kernel

/-- The guard's additional exception ticks, indexed `[k][n - 29][i]`, `i = 0` physical, `1` ordered. -/
def guardDebitTable : List (List (List ℕ)) := [
  @@DTABLE@@]

def guardDebit (k n i : ℕ) : ℕ :=
  if n < 29 then 0 else ((guardDebitTable.getD k []).getD (n - 29) []).getD i 0

theorem guardExceptions :
    ∑ x ∈ Icc 0 2 ×ˢ Icc 29 77, ∑ i ∈ range 2, guardDebit x.1 x.2 i = @@DTOTAL@@ := by
  decide +kernel

theorem guardWithExceptions :
    ∑ c ∈ guardCells, guardRowTotal c.1 c.2.1 c.2.2
      + ∑ x ∈ Icc 0 2 ×ˢ Icc 29 77, ∑ i ∈ range 2, guardDebit x.1 x.2 i = @@GDTOTAL@@ := by
  rw [guardTotal, guardExceptions]

/-- The old ledger columns of width `k`, load `n`: `i = 0` is `7-10 at 34-36`, `1` is
`large and gap 34-40`, `2 .. 8` are `gap 27` .. `gap 33`; trailing zeros dropped. -/
def oldTable : List (List (List ℕ)) := [
  @@OTABLE@@]

def oldRow (k n : ℕ) : List ℕ := if n < 29 then [] else (oldTable.getD k []).getD (n - 29) []

def oldTicks (k n i : ℕ) : ℕ := (oldRow k n).getD i 0

def oldRowTotal (k n : ℕ) : ℕ := ∑ i ∈ range 9, oldTicks k n i

/-- The old column for sizes 7 to 10 at dates 34-36. -/
def oldLargeSizes (k n : ℕ) : ℕ := oldTicks k n 0

/-- The old column `large and gap 34-40`. -/
def oldLargeGap (k n : ℕ) : ℕ := oldTicks k n 1

/-- The old gap columns `gap 27` .. `gap 33`, summed over the endpoints. -/
theorem oldGapTotal :
    ∑ x ∈ Icc 0 2 ×ˢ Icc 29 77, ∑ i ∈ Icc 2 8, oldTicks x.1 x.2 i = @@OGTOTAL@@ := by
  decide +kernel

/-- Guard and old-column rows sit only on the endpoint loads. -/
theorem guardRow_endpoint : ∀ k ∈ range 3, ∀ n ∈ Icc 29 77, ∀ j ∈ Icc 36 43,
    guardRow k n j ≠ [] → n ∈ endpointLoads k := by
  decide +kernel

theorem oldRow_endpoint : ∀ k ∈ range 3, ∀ n ∈ Icc 29 77, oldRow k n ≠ [] → n ∈ endpointLoads k := by
  decide +kernel

#print axioms rowPrice
#print axioms endTotal
#print axioms fineTotal
#print axioms coarseTotal
#print axioms weightCancel
#print axioms endPrice_nonneg
#print axioms reserveTotal
#print axioms guardTotal
#print axioms guardExceptions
#print axioms guardWithExceptions
#print axioms oldGapTotal
#print axioms guardRow_endpoint
#print axioms oldRow_endpoint

end Forest.Physical.EndTable
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
'''

total, rtotal = sum(T.values()), sum(sum(v) for v in R.values())
ftotal = sum(v for (k, n, j, m), v in T.items() if j <= 31)
gtotal, dtotal = sum(G.values()), sum(sum(v) for v in D.values())
ogtotal = sum(sum(v[2:]) for v in O.values())
text = (TEMPLATE.replace('@@TABLE@@', ',\n'.join(blocks))
        .replace('@@RTABLE@@', ',\n'.join(rblocks))
        .replace('@@TOTAL@@', str(total)).replace('@@RTOTAL@@', str(rtotal))
        .replace('@@CELLS@@', '{:,}'.format(len(T))).replace('@@RROWS@@', str(len(R)))
        .replace('@@FTOTAL@@', str(ftotal)).replace('@@CTOTAL@@', str(total - ftotal))
        .replace('@@GTABLE@@', ',\n'.join(gblocks)).replace('@@GTOTAL@@', str(gtotal))
        .replace('@@GCELLS@@', '{:,}'.format(len(G)))
        .replace('@@DTABLE@@', dtable).replace('@@DTOTAL@@', str(dtotal))
        .replace('@@GDTOTAL@@', str(gtotal + dtotal)).replace('@@GDROWS@@', str(len(D)))
        .replace('@@OTABLE@@', otable).replace('@@OGTOTAL@@', str(ogtotal))
        .replace('@@EPTABLE@@', eptable).replace('@@EPS@@', str(len(O))))
with open(OUT, 'w', newline='\n', encoding='utf-8') as f:
    f.write(text)
print('cells', len(T), 'total', total, 'fine', ftotal, '| reserve', rtotal, '| guard', len(G), gtotal,
      '+', dtotal, '| old', len(O), sum(map(sum, O.values())), 'gap', ogtotal)
