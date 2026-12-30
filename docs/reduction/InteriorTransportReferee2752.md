# Referee report on exact transport reuse at 2,752

All three identities in `bramcohen/w9-interior-transport`,
`docs/reduction/InteriorTransportReuse2752.md`, revision `95bfe4a482`,
pass for the specified tables and bounded donors. One induction
invariant and the benchmark description need clarification.

## Domain and dates — PASS

Use [Rates.take, site, per and finish](../../src/Uniform2752InteriorBandRates.lean)
with [tabs](../../src/Uniform2752InteriorBandRatesCheck.lean), 36 donors
of length ten, entries in [0,2³²), flags 0 through 7 and ordinary sites
0 through 45. These restrictions matter. Inputs.tables is a parameter,
and Inputs.j is a natural. For the physical front j ≤ 27 suffices
([Family](../../src/Uniform2752InteriorBandFamily.lean)). More generally
require all requested sites to be in range or fall back to scalar evaluation.
At the zero-basic case retain the shortcut in site, which sets the
whole site price to zero.

During per at slot t the largest site is t+9. Every valid ordinary
donor date s−n is therefore at most t−1. For t=0 there are none.
The omitted slot makes no requests. The prefix of length min(t,36)
agrees with the final list at each such date. The step appends once
up to slot 35 and never edits a previous donor. This proves prefix
stability by induction, or use rates_of_cert after establishing Cert.
A candidate final list must still satisfy the slot equations. finish
already uses the final list.

For s ≥ 10 let a=⌊(s−10)/4⌋. Each valid short date differs from
s−10 by 0 through 3, hence belongs to a or a−1. The block test
depends only on that quotient. Consequently there are at most three
nonempty selections, with values max X, max Y and max(X+Y) on
48 aligned rows. The last maximum must follow addition. In the replay
script the base is the earliest valid group, reversing the order when
two groups occur. Its index into the four results reverses too.
The guard at s=44 uses an extra date at lag 9 and its own 130 rows.

For all ordinary lags the displacement from s−10 is at most 9, so
a−group is between 0 and 3. The request block b satisfies b ≥ a for
per, arrivals and fronts. Disabled flag k masks b−1−k, or position
1+k−(b−a) in the site word. Negative positions disappear under right
shift. Thus the enabled mask is 15−((2·(7−f)) shifted right by b−a).
Negative dates must be zeroed before natural subtraction. Sites below
10 have zero ordinary transport.

## Long lags — PASS

In [Transport.fast](../../src/Uniform2752InteriorBandTransport.lean)
term k uses only row 5+k, i.e. lag 14+k, and LN[k]. Both FN and FG
use LN. For fixed band, date and k this gives one maximum on the last
eight donor coordinates. Replacing that donor by zero gives zero.
Flags therefore select between that saved maximum and zero. There is
no flag or guard dependence left in the enabled maximum. Distinct
bands still need their own donor values.

## Packed comparison — PASS with a corrected induction

Let B=2⁴⁸, H=B/2. Nonnegative coefficients and maximum row sums
4040, 4040 and 360 for JN, JG and each long table collectively bound
the single-row products below H. Even the final sum fits since
(4040+6·360+15)·(2³²−1) < H. The 15 includes guard early terms.
Linearity of the packed columns gives the exact dot product in each
digit. Every subtotal is bounded by the same nonnegative total.

For paired digits x,y < H the digit H+x−y lies between 1 and B−1,
so subtraction has no cross-digit borrow. The high bit is set exactly
for x ≥ y. If t retains only these high bits, shifting right by 47
places each indicator at the bottom of its own digit. The difference
is H−1 on winning digits and zero elsewhere. XOR selection thus returns
the larger entry, including ties.

Use a partition of **current row pairs** for the halving induction.
At length n set h=⌈n/2⌉. Output row r<h combines rows r and r+h
when the latter exists, with zero otherwise. Their represented sets
of original rows are disjoint and partition all previous rows as r
varies. Take unions of the represented sets at each step. The final
row represents the entire input. A residue class of the current half
length need not describe the original indices. For example after
130→65→33, output 0 combines original 0,65,33,98 and 65 is not a
multiple of 33. At stride six split after 6h digits, preserving each
lag column throughout. The eight padded long rows reduce to six
maxima in three rounds. Padding is valid by nonnegativity.

## Replay

Both supplied scripts were run at the cited revision. The reuse
script passed 938, 826 and 1074 pointwise comparisons, totaling 2838.
The benchmark generator's expected sums come from compile_band, which
itself uses packed reductions. They are not an independent scalar
reference. To check them separately run
`python3 -I -B docs/reduction/scripts/InteriorTransportReferee2752.py`.

This check reads the Lean tables directly. It checks the maximum
at each of 226 individual lane positions using a single H−1 digit,
then compares 3296 ordinary calls per band with direct scalar dot
products for zero, maximal, patterned and benchmark donors. It also
checks the two guard reductions per band. The scalar benchmark sums
are 18046492735233466 ordinary and 15302186440789 guard, matching
the generated goals. A summed timing probe alone cannot certify the
individual calls or the cost of the complete rate calculation.

The generated standalone Lean 4.33.1 probe passed both kernel checks
with only propext. In this replay the profiler reported 828 ms total
type checking, 5.33 s elapsed and 572096512 bytes maximum RSS.
