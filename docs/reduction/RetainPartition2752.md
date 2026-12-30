# Partitioning the 2752 Walk calculation at higher loads

## Approach

For the numerical estimates at loads 18 through 28, keep the exact
common denominator and compare the integer score before division.
Partition each ordinary transition by the pair (x,tx), the count and
tag transferred to the second age. This limits the number of live
intermediate rows. Decode each ordinary arrival polynomial once per
distinct (n,y,z,ty,tz) in a stage. Reuse its nonzero digits for the
sources with that key. Use the same decoding at stage seven, keeping
the diagonal e+l fixed within each terminal panel.

## Estimate

The unpartitioned group at load 17 reached 561312 keys in one width
and stage. The partition has at most 4(q+1) slices and each slice
can be released after its output has been formed. The improvement
depends on the largest slice. Compare the entire integer output at
small loads with the earlier algorithm before using the new layout.

## Exactness

An ordinary or fresh source fixes x and tx before emitting any digit.
The group key contains both. The output key contains them again as
the second age and its tag, independently of the rank transition.
Consequently distinct slices cannot contribute to the same output.
A fresh source still has seen=0 and its input mass still includes
the deck multiplier. Ordinary sources use seen=1. Neither the
normalization of a zero remaining count nor the inclusion flag
depends on the evaluation order.

All ordinary coefficients are nonnegative integers in base 2^(16q).
The product in RetainForward2752 bounds the sum of the coefficients
by a number strictly below that base. In a little-endian byte string
each digit occupies exactly 2q bytes, beginning at offset
2q(e+(q+1)l). Zero extension at the high end leaves every digit
unchanged. Index a digit by r=e+l and e instead of e and l.
For each r in 0 through n, e runs from zero through r. This bijection
retains all and only the allowed pairs. The seventh stage uses only
r=c-k at destination count c. The deck factors and tariff calls then
coincide term by term with RetainPanelNumerators2752.

## Checks

At load six, the new and old stage-six tables agreed as dictionaries
at each width (5001 distinct keys across widths, including fresh
sources). For each of the five terminal panels the three contributions
also agreed. At load ten, all three full numerators matched the
panel script. The last stage had 46322 groups, of which at most 5802
were live in one slice. The new run took 84.04 seconds and used
371,572,736 bytes maximum resident memory, compared with 86.32
seconds and 412,286,976 bytes for the earlier run. These are local
measurements. They do not establish a resource bound at higher loads.
