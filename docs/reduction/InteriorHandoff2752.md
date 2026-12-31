# J3 — small handoffs for the first-date sieve

Keep the [load calculation](InteriorLoadBound2752.md) inside
each shard. Use one shared literal H(r,f,z) per tuned band,
first class and near age, the original frozen coordinate upper
bound before wmix. No intermediate exact sum has to be exported.

## Local declaration

Split **additive** sums. Fix h until the final maximum.
At fixed i and type (long or short) let Nₛ be the shard's sum
of weighted levels in columns 7a+z for f≤a≤2. Use the same
h in every column. The divisor is dₛ=91·26^i. Keep each maximum
over competing profiles intact, including the running gap maximum.
If splitting a sweep, start from the true prefix maximum or
split between keys. Never sum pieces of a maximum as though
they partitioned its value.

Take D=65535. At H>0 publish just

    tₛ = ceil(D Nₛ / (dₛ H)).

At H=0 take tₛ=0. The local kernel goal in both cases is

    D Nₛ ≤ tₛ dₛ H,     0 ≤ tₛ ≤ D.

Do the products and comparison inside the declaration. A false
zero fails this check. The conclusion mentions the symbolic
shard function and a small literal. Keep that function opaque
to downstream reduction by applying the inequality theorem
directly. Pack the n rate shares of one (h,f,z) into a single
natural with 16-bit digits, at most 224 bits for n≤14. Extract by
shift and mask. If a declaration already calculates many columns
together, return a conjunction indexed by h,f,z with the packed
literals. Share the computation within the check. Zero vectors
and h<min(i,7) have implicit zero bounds.

The unrounded Nₛ/dₛ here pays the **rational** physical price
after the inner level ceilings. If the target instead includes
the outer ceiling of each completed (i,type,column) sum, keep
that sum in one shard and use its exact rounded value with dₛ=1.
For a split sum one may also use its rational bound and reserve
one extra unit per outer ceiling on each positive H coordinate.
There are at most 3·(29+6)=105 such units at fixed h,f,z.
For H=0 every summand vanishes. On the 208 samples every positive
H has at least 184 bits by replay. Check that lower bound on the
shared literals if using this reserve.

## Addition and price

At each (r,h,f,z) check the sum of tₛ as a natural, widening
before adding. If at most K shards feed this coordinate and
their underlying contributions sum to at most H, the sum is
at most D+K−1 for K≥1. Each ceiling adds strictly less than one
and the result is integral. This explains why the checks pass.
The proof consumer only needs the checked sum and the local
inequalities. K counts simultaneous addends, excluding the other
rates, h values and coordinates. Take the maximum over h and
any extra sample **after** summation.

With K≤256 the multiplier is at most 1+255/65535, leaving
room up to λ=257/256 even for the optional reserve, since
105·256·65535 < 255·2^183. For larger splits use b-bit words
with D=2^b−1 and test 256(K−1)≤D directly, allowing slack
for any reserve. Alternatively just verify the final share sum
against the chosen multiplier. At b=40 and K≤256 the extra cost
on 2,224,520,771 ticks is below one tick before rounding.

## Apply λ once

[wmix](../../src/Uniform2752InteriorBandFirstTerms.lean) is
positive linear on the seven entries. Divide the physical
first-date rate by λ before invoking MixFit with the unchanged
table. In [PhysicalDate.first](../../src/Uniform2752InteriorBandPhysicalDate.lean)
divide both rate and the program's outgoing weights on that
date by λ. The cap follows from the share comparison and
mixture is linear in rate. PhysicalStep and the alternatives
stay unchanged. Dead states stay dead. Use the unique first
block at j/4, with no ordinary branch at that date, and keep
all other dates unchanged.

In [pathW](../../src/Uniform2752InteriorFoldRecur.lean) the
product over 11 steps contains this date exactly once. The
mark predicate, terminal guard and initial mass are unchanged.
Hence the original Program.amount is λ times the new one.
Restore the factor on rational totals before the final ceiling,
using nonnegative weights. Even scaling the unchanged triple
and spill allowances as well gives

    ceil(257 · 2224520771 / 256) = 2233210306
    2239234048 − 2233210306 = 6023742 ticks.

This keeps the 4271/2 cap. The sharper original tick theorem
would require a separate comparison. The handoff uses its
slack explicitly.
