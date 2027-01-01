# Advance signed FullLow totals by one exponent

W21.71 extends W21.65 and W21.66. The split multiplication idea
also occurs in ReaderEvalSplit2752 at 9e876b2cb for Alias29Eval.
Here the displacement is 768 bits, the tables are FullLow and
the inner group aggregation uses the scatter check. Keep the
groups and their independent reconstruction tests unchanged.

## Induction for the outer powers

Use centerBase and centerInner from ReaderCenter2752. In the
Product namespace let a live entry carry two digits and a
signed current weight. The following signatures suffice.

~~~lean
abbrev CenterLive := ℕ × ℕ × ℤ

def advanceWeight (x y : ℕ) (h : ℤ) : ℤ :=
  let v := h.natAbs*x + ((h.natAbs*y) <<< 768)
  if h < 0 then -(v : ℤ) else (v : ℤ)

def advance (zs : List CenterLive) : List CenterLive :=
  zs.filterMap fun z =>
    if z.1 = 0 ∧ z.2.1 = 0 then none
    else some (z.1, z.2.1, advanceWeight z.1 z.2.1 z.2.2)

def future (j : ℕ) (zs : List CenterLive) : ℤ :=
  (zs.map fun z => z.2.2 * centerBase z.1 z.2.1 ^ j).sum

theorem future_advance (j : ℕ) (zs : List CenterLive) :
    future j (advance zs) = future (j+1) zs
~~~

For any x,y,h, advanceWeight x y h equals h times centerBase x y.
Rewrite shift by multiplication by 2^768 and distribute over
addition. In the negative branch the negative of the cast of
natAbs is h. In the nonnegative branch the cast itself is h.
Induct on zs. The empty sums vanish. The skipped head has
base zero and contributes zero at positive exponent j+1.
For every other head use the weight identity and pow_succ,
commute factors and add the tail induction hypothesis.

For each fixed inner exponent t begin with one entry per group
whose centerInner t is nonzero. Removing weight zero preserves
every future j. Read the current sum before advancing, including
the first read where a zero base may contribute. After l steps
future j equals the initial future (j+l), by induction on l
generalizing j. In particular the current sum is centerSum l t
by the definition of future at zero. For shapes 4 and 5 use
(t,l) = (m,k), otherwise use (k,m). After l = 28−t omit the
update. Never carry the live list from one t to another. The
outer recurrence is confined to one existing row check.

## Replay

Run python3 -I -B docs/reduction/scripts/ReaderCenterStep2752.py.
It compares all six output digests to the signed expansions
in ReaderCenter2752 and ReaderEntrant2752. The counts below
exclude the initial inner sums.

| Shape | Live terms | Updates | Negative updates | Peak current weight bits |
|---|---:|---:|---:|---:|
| 0 | 28 | 0 | 0 | 21736 |
| 1 | 3248 | 3024 | 2646 | 173724 |
| 2 | 23548 | 21924 | 5292 | 1254053 |
| 3 | 133168 | 123984 | 74844 | 7043728 |
| 4 | 373694 | 348754 | 217919 | 18834591 |
| 5 | 336719 | 314244 | 199334 | 16983737 |

All 2610 rows matched by digest. Of 811930 updates, 500035
have negative weights. There are 811174 nonzero low multipliers
and 761586 nonzero high multipliers, each below 2^18 from the
reconstructed digits. Peak counts sum bit lengths of current
weights only. Kernel retention of earlier lists could dominate
this count. Use bounded slices if necessary and reprice them.

## Price

Reserve 9000 B above W21.65 and W21.66, 0 μG. For shapes 4 and
5 only, the W21.65 model leaves 1223.15 × 2/3 − 500.48 =
314.95 CPU seconds to outer terms before its integration allowance.
Displacing one third of that would save 104.98 s. Reserve 24.98 s
for new list operations and signed handling, yielding −80 CPU
seconds of sensitivity. Claim no reduction for shapes 0 through
3 and no extra idle credit. At zero displacement this costs
24.98 s. The new step can lose if large powers were already
shared or if the repeated allocations are expensive. Pilot one
full shape in the queue before adopting either change.
