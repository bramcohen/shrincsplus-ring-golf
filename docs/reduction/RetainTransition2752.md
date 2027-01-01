# Transition before row grouping at 2,752

The input is an output list from the previous block and a list of new
entries. Each new entry records its initial window and its digit
function. The ordinary entries use their own bit, the seen flag true
and the refined incoming digits. New entries use both flags false.
Each source emits one list for every n from zero to q, subject to the
same guard on the remaining count as in vectorCost.

At most q+1 rows per source are considered and each row has at most
8(q+1) entries by the packed emission calculation. This direct form
serves as the equality to prove for grouped expansions. It is expensive
at the upper end, where the loose per-source bound is 6728.

Expand a list by scaling each source's emission by its weight and
appending. Its value equals the weighted sum of the source prices by
the batch expansion lemma. The packed input and cost equalities turn
the ordinary part into ordinaryStep. Appending emissions from the
new sources adds the ingress price. A binary index uses five bits per
count, two bits per tag, and one bit for the output flag. Equality of
states is checked separately by the sweep. The index therefore has no
role in the soundness proof.
