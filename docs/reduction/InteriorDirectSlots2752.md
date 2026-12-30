# Less list construction inside the forward pass

## Approach

Keep ratesN as the reference for this pass. First remove
temporary pairs in donor maxima, then evaluate the fixed
eight flags and early charges directly. Preserve arbitrary
lengths and arbitrary constants by construction. Use only
the light runtime imports for closed comparisons.

## Estimate before Lean

Each of the 36 selection steps combines up to eight rows
of ten donors. In a band with ten-entry rows this constructs
2520 pairs, 2520 list cells for the zipped data, then 2520
new result cells and 2520 maximum comparisons. Retaining
only the result cells and using arithmetic maxima could
save several hundred milliseconds on the roughly 4.5 s
test for load 21. The early steps still need the two
site prices, including their full transport. Converting
these to direct scalar operations also avoids filter,
take and iterator structures. Use the first band and a
late test band so these effects can be distinguished.

## Math for the proof

For two lists recurse together. If either is empty, zip
and the new function both return the empty list. At two
nonempty heads x,y the head is (x−y)+y, equal to max x y
by truncated subtraction. The tail agrees by induction.
By function extensionality the two fold step functions
are equal, hence the fold is unchanged on any list of
lists including the empty list. Rewriting the one donor
calculation in the state update preserves the whole fold.

For early t < j the stopping index t+2 gives exactly two
sites. Compute the count as one for each nonzero value
and the maximum using truncated subtraction. These agree
with the filter length by four Boolean cases and with
the original left fold since max 0 x = x. Retain the
same vector branches for counts zero, one and two.
For every flag the original ceiling and maximum are
therefore unchanged. At t = j retain the fixed row.
For ordinary or terminal slots use the existing formulas.

## Direct slot measurements

The load 21 and load 26 closed checks took 4.81 s and 2.38 s
respectively (1,648,704 and 1,205,200 KiB process peaks). Both
checks compared the whole result with the reference literals.
The first timing is within run-to-run variation of the previous
version. There is no demonstrated general speedup here.

## Sharing a guarded word

Move the flag-independent tests out of the eight reads. There
are up to 2,720 ordinary site reads for j = 1, with only 340
different triples of slot, site and block. The intended saving
is seven conjunction evaluations per triple. At a few tens of
microseconds each this might save around 0.1 s. Check it on
the same load before changing any callers.

Use a natural number tag. Zero means to compute the scalar
fallback, one means a zero word, and any valid packed word z
is represented by z+1. If the basic numerator vanishes, return
one, since both the scalar fallback and the reference return
zero. Otherwise test the original conjunction without f < 8.
When it holds, return z+1. Decoding a positive tag with f < 8
gives exactly the original read since (z+1)−1 = z. At f ≥ 8 or
a zero tag use the scalar fallback. This also agrees at a zero
basic numerator. The resulting site function agrees for every
input, hence by extensionality it can replace the site function
in all three branches of the slot definition and in the fold.

### Measurements and price argument experiment

Sharing the site guard passed the same two comparisons at
4.23 s and 2.07 s, with peaks of 1,610,432 and 1,180,080 KiB.
The change includes the direct donor fold. Compare against
ratesN as well as ratesD because the timing spread is large.

The next isolated comparison is local to layout 93. Its
amount uses eight list reads and its column values use up to
twelve. This is at most 5,440 reads for 272 calls on load 21.
Eliminating them could save a few tenths of a second. Try a
single proof of equality on the full input shape before
replicating the calculation for the other layouts.

For a list literal of length eight, the expression getD i 0
reduces to the indicated argument at i from zero to seven.
The analogous rule holds for the four column maxima. Replace
each read using this reduction, keeping all nested additions
and multiplications in the original order. At the ten-entry
input and eight-entry shape, both fixed price matches select
their first branch and hence agree by definitional equality.
At other lengths both select the original fallback verbatim.
Rewriting this evaluation function at layout 93 then leaves
priceF unchanged on every grouped input. No assumptions on
the width or the sizes of coefficients are used.

The load 21 check took 3.71 and 3.73 s versus 4.23 and 4.25 s
for the shared guard alone. Apply the identical argument to
the other layouts. The four-column and eight-fee-input arities
are the same in each case. Use separate modules so each proof
checks only one layout. To lift to arbitrary shapes split the
match in the new function first. Its negative branch uses the
old evaluation directly. In the positive branch substitute
the given shape and reduce. To lift to arbitrary descriptors
rewrite the four equalities in the positive Sum branch and
retain the original price in the negative branch. Substitution
in tenSite and then the fold gives equality for arbitrary
inputs. The expected gain scales with the ordinary call count,
so at j = 27 the corresponding saving may only be 0.12 s.
