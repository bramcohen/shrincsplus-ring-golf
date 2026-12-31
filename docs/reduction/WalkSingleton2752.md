# Merge singleton older tags and narrow the second broad step

Use the WalkBill forward operator and WalkPairedTags2752 (PT).
For an older count n set

    def canonical (n t : Nat) := if n = 1 ∧ t = 3 then 2 else t

At the output of each step through six, apply this map to the
**copied** tags tx,tr of the new ages two and three. Leave the
new age-one tag alone. Do this only when pushing already computed
contributions to a state or indexing the input panel. Do not
merge coordinates inside an envelope maximum.

## Why the quotient preserves price

Compare states with equal counts, incoming bit and age-one tag
whose older tags agree after canonicalization. At count one the
badge lists for tags 2 and 3 both consist of the single 4.
Thus all factors of the admission polynomial agree. On copying
the age-two tag to age three, a count one either remains one or
becomes zero with the prescribed reset. Age three is discarded.
The other copied tag comes from an identical age-one tag. All
rank and envelope keys apart from the copied panel tags coincide.
Therefore the forward transitions have equal sums into each
class, for the narrow and broad parts separately.

At seven the hot argument is identical. In WalkFees.cold,
for a singleton the extra option available under tag 2 is to
use one four instead of one eight. Replace that choice by the
eight. It consumes exactly the same count, so the budget filter
and both clipped lengths are unchanged. For age two the affected
coefficient pair increases from (4,4) to (8,8), and for age
three from (1,4) to (1,8). Every other factor has nonnegative
coefficients. Induction on multiplication shows domination in
every coefficient. The reverse inequality of maxima follows by
option inclusion. Suppression of the third age for d≥2 is common
to both states. Thus every cold maximum agrees, also if both
older tags are changed by successive applications. The T=1 hot
cap uses no extra older tag. Backward induction now makes every
continuation constant on classes. Summing masses within each
class preserves the dot product by distributivity. Use exact
aligned sums or perform original individual roundings first.
If combining before an upward division, the ceiling of the sum
is at most the sum of ceilings by adding their upper bounds.
This only gives an upper comparison to the former price.

## Second-step restriction

The first step has no ordinary input. Its output age-two tag
comes from a bit at the start. Therefore tr on step two is a bit,
including reset. Moreover the ordinary zero input on step two
with x positive has tx in {2,3}. Indeed the first step had
outgoing zero and empty demand was discarded. Its nonempty
terms have tags 2,3 even on the narrow side, and a reset would
have x=0. Thus in a fresh-compatible panel with x positive,
a=0 in the PT formulas. There Y=aE is zero. Keep the fU correction
even there. At x=0 allow a to be nonzero. A second-step ordinary
one term can still contribute to Z throughout.

## Counts

Run python3 -I -B docs/reduction/scripts/WalkSingleton2752.py.
Output SHA256 2ea5c4080099d81a329365bac792fa337fca9afb3322149a47075205b4350cd8.
This exercises 6728 singleton cold comparisons. The ordinary
panel count becomes 172041 using 1,3,4 choices at zero, one and
larger counts. Step two uses 93633 and the fresh intersection
with x=0 has 4324. Keep all 50876 fresh panels and all reset
corrections. The number of paired products becomes

    3·(2·50876 + 3·93633 + 4324 + 4·(3·172041 + 50876))
    = 7964913.

Against PT this saves 1495263 products. At 45 μs twice, reserve
another 20 CPU s for routing and class accumulation to leave
114.573670 CPU s. At 30 μs the net is 69.715780. No separate
narrow or memory credit. Reserve 9000 B for cold domination,
9000 for transport and 4000 for step two. Reprice for an already
sparse parent. No timing or Lean validation is implied.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.3 W17.SG | 3 | astra-w17 | WalkSingleton2752 after PT | 0 | +22000 | −114.573670 |
