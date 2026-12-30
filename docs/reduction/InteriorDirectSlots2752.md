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
