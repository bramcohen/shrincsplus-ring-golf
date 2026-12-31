# Private cells from enumerated large arcs

The pricing argument in HeavyHeadBatch needs Minimal on sets. The
route argument gives Enumerated on lists. The following converse to
the ordering step supplies the missing condition.

For an enumerated list and index i let z be the maximum of the lower
endpoint of arc i and the supremum of the upper endpoints at all
strictly earlier indices. Use zero for the empty supremum. Validity
implies lo < hi for each arc by the finite 6 by 33 endpoint check.
Since the upper endpoints increase strictly, z is less than the
upper endpoint at i. Thus z belongs to its half-open interval.

No earlier arc contains z, since its upper endpoint is at most z.
For a later j, strict increase of lower endpoints gives lo(i) < lo(j).
Every earlier k satisfies hi(k) < lo(j) by the prior field at k,i,j.
Thus z < lo(j). This proves Minimal without any assumption on gaps
and covers the first and last indices as well. For either strict
supremum bound the right side n is positive. Bound every summand
by n−1 and apply sup_le, including on an empty index set.

The list is uniquely recoverable from its set. Its strict lower
endpoint order implies nodup. The canonical ordered list of the
same set is also strictly increasing by Minimal.sorted. The two
lists are permutations by nodup and equal membership. Opposite
strict comparisons are impossible, so the sorted permutation
lemma gives equality. This allows grouping all small lists under
a single canonical large list in the head bound.
