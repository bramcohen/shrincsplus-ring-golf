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
rows and pad the high half with zeros. For each column keep a partition of
the original row indices. Initially each row represents its singleton.
Merging two rows takes the union of their disjoint sets and the
maximum over that union. A padded row represents the empty set
with value zero. The last row therefore takes the whole maximum.
For example, after 130 → 65 → 33 the partition need not be into
residues modulo 33. Only the fixed column is preserved throughout.
The Lean proof below pads once to a power of two before halving. For each original request substitute the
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

## Packing the choices at one ordinary site

For s ≥ 10 let a = (s−10)/4 with integer division. The valid dates
span groups a through a−3. Negative dates have no contribution.
At any ordinary request the block b is at least a, since s ≤ t+9
in per, s ≤ j+9 at a front and b = s/4 at an arrival. Enable bit i
for group a−i. The four-bit mask at flags f is

    15 − ((2·(7−f)) shifted right by b−a).

Indeed disabled bit k of the flags refers to group b−1−k, hence
to bit 1+k−(b−a) if this lies in the mask.

Use one base-2^48 digit per mask m = 0 through 15. For each lag
contribution outside the joint maximum multiply its unmasked value
by the constant with digit m equal to bit i of m. Here i is the
distance of the lag's group from a. For the short lags use three
constants with digit m indicating m mod 4 equal to 1, 2 or 3.
Multiply by the three maxima, ordered newest group, preceding group
and both. These products add without carries because the row sum
including all long lags and early terms is below 8192. Digit m of
the sum is exactly the requested transport. Dates below 10 use zero.
The guard still uses its own two direct evaluations.

The cost test adds a list of 46 packed site words and uses a shift
and remainder after looking up the site and computing the mask.
This removes all donor list indexing from subsequent ordinary calls.

With a common list of 36 synthetic ten-coordinate donors, the
synchronous Lean profiler (`Elab.async false`) reported **903 ms**
type checking, including 865 ms for the ordinary sum of 3296
requests and the remainder for the two guard requests. Peak RSS was
518880 KiB. The ordinary test traverses every t from 0 through 43,
all eight flags and t ≤ s < min(46,t+10), even at early and omitted
slots. Its checked total is computed independently by the scalar
lookup in the replay script. At this rate the two checks project to
2.44 CPU hours across 9704 bands, excluding arrivals and fronts,
tariffs, charges, proof integration and startup. This is a timing
estimate on synthetic inputs, not a bound on the full build.

To reproduce the timing, redirect the output of
`python3 -I -B docs/reduction/scripts/InteriorTransportBench2752.py`
to a fresh scratch Lean file and run Lean on that file alone.
The standalone version specializes the guard to site 44. Its
synchronous run took 1.06 seconds of profiler type checking and
518368 KiB peak RSS. Both checked sums use only propext. The probe
compares sums, so it measures cost without certifying the pointwise
identity. The separate Python replay checks individual requests.

## Parametric lane proof

Use Wide.vec of width w+1 with H = 2^w. Write D = G+x−y for
the guarded difference, where G repeats H. The equivalent selector

    t = D AND G
    y + (D AND (t − (t shifted right by w)))

avoids two XOR operations. At a digit with x ≥ y the low bits of
D are x−y, and otherwise the mask is zero. For the proof use
Wide.plus, minus, times and band. The guarded digits lie in [0,2H).
Testing the H bit gives H times the vector of comparison indicators,
so shifting right by w recovers that whole vector by exact division.
Subtracting it gives the repeated low masks. No shift distribution
lemma for arbitrary packed digits is required.

For a stride d pad the input with zero scores to d·2^k digits.
Split a vector of length n+n at n by the finite sum addition formula,
factoring out 2^(n·(w+1)) in the second sum. Wide.vecBound on the
first half justifies division and remainder. Apply the selector, then
recurse at k−1. For each final digit i < d, prove the output is an
upper bound for every input digit at i+d·j with j < 2^k and is
attained by one such digit. In the successor case use the two halves
at j and j+2^(k−1), choosing the larger for attainment. Padding
does not affect a nonnegative maximum. This uses one symbolic
induction, with depths 6, 8 and 3 for the actual three tables.

## Linking the packed dot product to maxdot

A table of nonnegative rows R has a transposed list of m words.
Use the fold P([]) = 0, P(x::xs) = x + 2^48·P(xs). The head
column packs each row's head with default zero. Recurse on the row
tails. For a price vector a of length at most m, induction on a
gives dot(a,columns) = P(map (dot a) R). At a cons step use
linearity of P and dot on a single row, including an empty row.
This conversion is independent of the digit size. For n ≥ length R,
P of the scores equals Wide.vec at n with default zero, by induction
on n. If all a entries are below 2^32 and each row sum is at most
4040 then all scores are below 2^47. For stride one, reduce_le says
the result is at most b precisely when every row score is at most b.
Apply the same criterion to the scalar maxdot fold to get equality.

Precompute the column literals from the Lean tables, then check
equality to the transposition once, outside the site loop. Table
length and row sums are also constant checks. Use fallback on a price
vector that fails its length or digit checks. This works separately
for each of the six long maxima as well as for the short table.
The separate version uses up to 18 rounds per donor before sharing,
and permits testing the ordinary lookup independently of six-way
interleaving.

## Unconditional lookup proof

To avoid a domain premise on the caller, cache an upper bound next
to each packed word. Use a list of terms (kind, value) with seven
kinds. Four correspond to a single active block at distance 0,1,2,3
from the newest block. Three correspond to the nonempty masks on
the newest two blocks. Each kind has a constant multiplier with
16 zero-or-one digits. Multiply by value and sum. The simultaneous
upper bound is the sum of all values. If it is at least 2^48, take
the direct packed-dot route instead. Otherwise linearity of Wide.vec
and digitVec prove the lookup equals the sum of the active terms.
This check needs no global hypothesis on donor sizes.

At site s set a = (s−10)/4, using natural subtraction. For each
n in [10,19], i = a−(s−n)/4 is below four and a−i = (s−n)/4.
For n in [10,13] it is below two. Read the four enabled bits at
a, a−1, a−2, a−3 directly from take's disabling predicate. This
also works near zero, where unavailable dates contribute zero and
some bits duplicate one another. Encode the bits as a number below
16. The short term at the low two bits uses the corresponding
masked four rows. When both bits are off the dot with the empty
selection prices of four zero rows vanishes. This follows by
induction on the coefficient row. For later lags compute the
unmasked maximum once per lag and source. Each disabled row has
maximum zero by the same argument. Treat the first two linear
terms as lag 10 and lag 11 contributions. Substituting these
identities into the fixed six-step fold proves the cache formula.
The finite cache contains sites 0 through 45. Guards, larger sites
and failed size checks use the direct formula with verified
transposed tables. The proof of the lookup is symbolic in the donor
list. Only the seven multipliers and sixteen mask codes need small
constant comparisons.

## Explicit tables for separately checked slots

Across multiple independent kernel checks use an explicit table in
place of the implicit sixteen-way cache. The certificate supplies
a pair. Its first component has 36 triples indexed by s−10 for
10 ≤ s ≤ 45. The triple holds joint maxima for newest only,
preceding only and both. The second component has 36 rows indexed
by donor date t with six maxima each in lag order 14 through 19.
This needs 324 scalar entries and no packed overflow test. The
same block argument applies directly to the three cases. If no
block is enabled all 32 short prices are zero. Invalid dates and
disabled long terms have eight zero prices. The two early terms
are read directly from the selected donor rows. Outside the range
of the short table and at a guard call, use the original site.

Compute the tables from the complete donor list with the unguarded
table FN. Each valid date below 36 reads its donor with default
zero10 even on a shorter list. For perT the largest requested s is
t+9, hence on every valid lag s−n < t. The full list agrees with
the prefix of length t there. Replacing site calls under the slot
maps therefore gives per on the prefix. For finishT no truncation
is needed. Substitute the site equalities under the arrival and
front maps, leaving guard calls unchanged. The arguments need no
certificate for the donor sizes because the scalar fallback of
the column evaluator applies. These equalities hold before the
caller rewrites the computed tables to the supplied literal.
