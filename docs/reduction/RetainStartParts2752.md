# Splitting a first transition by retained count

At load six, the first degree-four band at width 32 exceeded the
single-module memory target. Its input has 40 nonzero column weights.
Grouping by retained count gives 10, 12, 9, 6 and 3 such weights.
For degree five there are 36 weights, and for degree six there are 21.
Use the same decomposition at width 64.

At fixed total degree, partition the input by the smaller of the
retained count and five. The ranges zero through four and the
last class cover every input exactly once. Rendering independently
within these classes preserves every weighted sum by linearity of
filtering and concatenation. A final radix reduction can therefore
merge the six lists. Individual output keys may occur in several
classes, so this last reduction adds their weights. The Python
generator checks equality to the original unpartitioned totals
before emitting the comparison.
