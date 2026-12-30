# Reusing exact site transport at 2,752

## Approach

Evaluate the short maximum once per site and nonempty subset of the
donor blocks it touches. Evaluate the six independent long maxima
once per donor. Keep the early linear terms as written. This refines
[the packing scheme](Uniform2752InteriorTransport.md) within a single
band, without storing any per-band witness in the source.

## Estimate of the bill

The replacement is equal to Transport.fast for each call, including
zero prices. The change to the J3 bound is zero ticks. There is no
monotonicity assumption on later tariffs or the selected donors.

## Math for the proof

Use the final list of 36 donor vectors. At a call from slot t the
site s is at most t+9, and the smallest ordinary lag is 10. Thus
every requested date is strictly below t. Later extensions of the
selection list leave these calls unchanged. For final arrivals and
fronts the full list already applies. At negative dates and dates
above 35 use zero. For ordinary s from 10 through 45, let a be the
block of the earliest valid date in [s−13,s−10]. The four dates
span at most blocks a and a+1. Within either block, take uses the
same flag for all valid dates. Form two vectors X,Y of 48 scores by
summing the corresponding contributions to JN separately. All calls
use one of 0, max X, max Y, max(X+Y). In particular one must add
before taking the maximum in the last case. There are at most 108
nonzero reductions. At s=44 with guard, use the two actual calls
with flags 3 and 7 directly and the 130 rows of JG.

For each lag 14 through 19, a donor contributes either zero or the
maximum for that donor and lag alone. At most 36 sets of six maxima
are required. Transpose the six LN tables into eight columns, using
digit 6i+k for row i of lag 14+k and padding missing rows with zero
to eight rows. Three rounds of halving leave the six required answers
at digits 0 through 5. Each round compares rows with the same k.

For a single table with rows indexed by i and input x, precompute
one constant per column j with digit i equal to the coefficient at
(i,j). Multiply by x[j] and sum. By distributivity this is the sum
of the row dot products times their place values. Use radix 2^48,
with input coordinates below 2^32. The largest row sums are 4040
for JN and JG and 360 for LN. Thus every dot is below 2^47 and
digit extraction is exact. The same proof works for an arbitrary
subset of the lags. Check length ten and the input bound on each
donor, using the scalar expression outside the checked domain.

For two packed halves x,y of equal length let G have digit 2^47
everywhere. Then G+x−y has no borrows or carries and its guard bits
are the comparisons x[i] ≥ y[i]. Mask by G to get t. The digits
of t−(t shifted right by 47) are zero or 2^47−1. Selecting the low
bits of x with that mask and the other bits from y yields the digit
maxima. At each round split after the ceiling of half the remaining
rows and pad the high half with zeros. Induction on the rounds,
tracking the maximum in each residue class of the stride, gives
the claimed reductions. For each original request substitute the
appropriate short and long results and leave the early terms in
place. Pointwise equality extends through per, step and finish by
congruence and induction on the prefix length.

## Lean cost plan

First time the hot arithmetic in isolation, with the actual column
constants and distinct bounded synthetic donors. Per ordinary site
allow 32 constant products, two partial sums and three six-round
reductions. Per donor allow eight products and one three-round
reduction of stride six. Each guard costs 40 products and eight
rounds. In total this is at most 1520 products and 772 packed
comparisons per band. Keep the columns as shared Nat literals and
verify transposition once against the small tables. Avoid reducing
table definitions inside a site. Time the arithmetic separately
from list indexing and the rest of the band certificate.

## Checks and timing

Run `python3 -I -B docs/reduction/scripts/InteriorTransportReuse2752.py`.
It reads JN, JG and LN from the Lean tables and reconstructs the selected
donors from the ordered requests of three scalar rate evaluations, one
per width. It checks the active dates against the repeated observations
and compares every requested transport value. All 2838 comparisons
passed.

In Lean 4.33.1 an isolated arithmetic test using Init and three
`decide +kernel` checks used 102 ms of profiler type checking time
for the three checks. With profiling on the entire file the reading
was 111 ms. Whole process times were 4.17 and 3.64 seconds including
startup. This test used the actual transposed columns, distinct
synthetic 32-bit inputs, ordinary dates split two and two, and Python
scalar reference sums. It excludes building the input rows, looking
up results at each site and the rest of the rate calculation.
