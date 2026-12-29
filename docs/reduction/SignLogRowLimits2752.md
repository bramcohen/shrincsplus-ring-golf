# Longer logged searches and first-pass prefixes

## Approach

Use the search limits in `scripts/fs_owner_layout.py`. The HT0
sequence has limits 1100000, 11800 and 2540. The owner search has
1150000 offers and child limits 12250, 2640 and 1250. Keep the
full ordered list in a machine simulation. Use an initial segment
for the first-pass pricing certificate.

## Estimate

The two new offer limits exceed the priced lengths by 201480
and 427819 respectively. The upper two stage limits are unchanged.
The refusal budget remains 14. No success or ordering claim about
the longer child searches follows just from the numerical limits.

## Proof

Induct on the shorter list. Failure on an extension implies failure
on the prefix. Both computations test the same head. After a matching
refusal the budget decreases on both sides, and otherwise it stays
unchanged. The empty list and zero remaining budget always fail.
Apply this to the take/drop decomposition of the actual ordered list.
Distinctness passes to the shorter list. The refusal identity for
the unit policy gives exhaustion on the embedded prefix. This is
conditional on the machine producing the indicated ordered offers
and the simulation reporting failure in the stated predicate.

For a draw split, derive the offer order from the nondraw coordinates.
Use the take-prefix embedding as the address map. On a full sample,
the simulation hypothesis feeds the draw coordinates to the same
ordered refusal test. Its failure yields the first field of the
first-pass estimate. Projecting the product measure to its first
factor transfers the given shortage estimate.
