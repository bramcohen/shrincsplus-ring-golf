# Two views of each continuation page

## Approach

Retain a marked and a reconstructed view of each page of the
[degree-six calculation](LateDirectSix.md). To test the stored
entries use the next reconstructed view. To construct a new
reconstructed view use the next marked view. A proof for one block
can therefore use two views supplied by the next block without
recursing through a missing chain.

## Estimate

The [paired replay](LateDirectPairPage.md) stores 293,966 nonzero
fine entries. At load 20, checking one sample of 550 pairs in
block 6 with the older degree-seven cutoff took 22.2 seconds
of kernel checking on the development machine. Forcing every
reconstructed state through its coordinates before the call
gave 22.6 seconds on the same pairs. These are timing samples,
not a measurement of total verification cost.

## Math for the proof

Write P for the true next page, extended by zero on invalid count
tuples. Its valid rows are monotone under tag increases and the
age-one row with empty first cohort and central count at least
six ignores that tag. Maintain the following two comparisons at
the same time.

* The marked view covers P with marker C. It contains stored
  upper charges and C elsewhere, after raising the queried state.
* The reconstructed view covers P with a possibly smaller marker
  D. It contains the same stored charges, filling missing ones
  by one step on the marked successor, also after raising.

Use the second comparison to prove the current slot bounds.
Before accepting a nonterminal slot, check that the unscaled
continuation is strictly below D. Its comparison then reduces
to an ordinary inequality. When substituting a checked invoice
upper bound for the exact invoice, use monotonicity of addition and
upward rounding. The same holds for the pool test.

For the new marked view, the slot bounds suffice. For the new
reconstructed view, use only the first comparison. Positive
coefficients pass a marker through a sum or product. If the
unscaled result reaches C, division by the scale with upward
rounding and rounding to the grid give at least the corresponding
rounded image of C. The terminal block ignores the continuation
and may retain C. A present slot replaces that computed bound
using the already proved slot inequality. Apply the raising
inequality after filling so the check only concerns the stored
state. This gives both assertions for the new page.
