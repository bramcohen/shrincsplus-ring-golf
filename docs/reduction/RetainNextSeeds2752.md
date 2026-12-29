# First columns at loads seven through nine

The [forward replay](RetainExactNext2752.md) starts with no ordinary states.
At block one its fresh columns have unit multiplier one. There are 294,
450 and 660 such columns respectively for each width, with no duplicate
column keys. The corresponding numbers of states after rendering are 419,
618 and 870.

The first two flags are false. The four counts fit in five bits each and
each remaining tag fits in two bits. Thus the 26-bit row index orders the
columns by the tuple of counts and tags. Sort the last digit within each
row and retain its coefficient. The [generator](scripts/RetainNextSeeds2752.py)
emits these pairs for each [configuration](RetainNextInputs2752.md).
Check the ordered list directly against the radix expansion before folding
with `attach`. Rewriting by the list equality in the fold gives the
first rows without evaluating any later transition.
