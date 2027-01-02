# Recover the HT3 selection on a shared frame

Take H to be the empty extension of the final installed table.
The population oracle agrees with it on D. In particular the
classified cells agree by bank coverage, so same_tau lets us
use H to compute all inverse endpoints of the population reader.
For the top input use inputLeaves_eq_shifted_scanInput with
snapshot undo raw H D, zero seed words and the reflexive schedule
on H. Endpoint agreement is reflexive. Rewrite tau_shift_eq_reference
then use at_endpoint pointwise. This proves inputLeaves H sk =
scanInput (tau hb 3 0 inverse) for the installed coefficients.

Assume an actual Launch at H,sk. Every call of fullPass on this
input belongs to queryList of diagnose sk under H. Indeed calls
and queryList follow exactly the same pure and query-bind equations.
Expand root, take the right summand of the leaves bind, drop the
result map, then take the left summand of the diagnosis bind.
Hence every such call lies in used by all_used and survives the
mask. For any frame mate the answer on that support is unchanged.
All HT3 cells are direct by topCell_direct, so on each of them
inverseTable is the ordinary word and direct_word identifies
that word with the installed answer.

Select the very same topRead map and the vector of HT3 labels
from this Launch on both tables. Its success is topHit by definition.
Its matchesBlock on each follows by splitting on calls membership.
By select_of_success (or uniqueness of matched cylinders) rec3
on both tables is this vector, with the same carry. No Launch
on the second table and no equality off the actual scan support
is needed. Thus for each d the HT2 tag agrees by inverse_tau and
the definition of Step.tag.
