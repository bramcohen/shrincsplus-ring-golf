# Reduce measured live demand to the actual source readback

The measured book already has a weight-preserving copy involution
`Copies.perm`. At a leaf (b), its ordinary and spare source words
are rewritten using (b)'s free assignment. Denote the resulting
fine index by (i'). The exchanged leaf carries the original paired
free words, read from (b)'s fine index, and the same suffix tape.

All retained original coordinates have no send in the ordinary
part of this pairing. Their original values survive the write.
The stable-record theorem therefore gives exactly the same snapshot
after the copy exchange, including the original raw table, private
coin and all retained words. This statement does not assert that
the genuine completion from the spare assignment is unchanged.
That completion can inspect rewritten spare words.

For any target table (y) on (D), the exchanged book table is (y)
exactly when the paired original words agree with (y) on the
observed free coordinates of (i'), and the actual outside table of
(i') agrees on the remaining observed coordinates. These are the
two pointwise equations obtained by expanding the book's fill. In
particular this comparison uses the outside table after the copy
exchange, not the old one.

Suppose on every live exchanged leaf both equations identify the
physical table with the original installed source table of (b)
at the chosen column. For any atom of signing coins and physical
table, reindex the weighted measured demand by the copy involution.
Its weights are unchanged. The private coin and column key stay
fixed, and whenever the reindexed demand indicator is one, the
source indicator at (b) is one by the two equations. Since all
weights are nonnegative, the live demand is at most the full
unconditional source mass. The source mean can then be evaluated
from the private-coin book law and the independent column marginal.
This addresses exactly the hypothesis needed for a fallback
matching on the physical atoms, with no requirement to preconstruct
a physical fallback on unusable leaves.

The substantive missing inputs are the two live readback
equations for the actual service and addresses. Even with one
observed non-bank coordinate and no free sends, one cannot derive
them from matched source distributions: an outside table always
equal to zero gives all its live demand to zero, but the source of
an independent uniform bit assigns mass only one half to zero.
