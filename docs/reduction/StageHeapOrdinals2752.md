# CERT.3.2.6.C — distinct frame ordinals along one lower search

At a logical heap configuration let len(j) be the
number of records in frame j. Seek, row and resume
steps change the active frame, STEP, or the cursor,
while preserving every len(j). An ordinary tip
extends the active frame by one record, including
when it flags a twin. An accepted match also extends
the active frame by one. A refused root-child match
does not extend the frame and enters stopped. Stopped
is absorbing and has no additional queries. The
ledger fields do not affect these statements.

Thus every record length is nondecreasing. Each
ordinal in a phase has the active frame and that
frame's current len as its rank, with scratch and
output distinct when both are used. If that phase
has an ordinal, either the next length at its frame
is strictly greater than the ordinal's rank, or the
successor is stopped. The latter clause is needed:
an attempted output may consume an answer and then
be refused without being committed.

Concatenate the per-phase ordinal lists along the
same finite orbit used by trail. Pointwise length
equality of queries and their ordinal lists proves
that the concatenated lists have equal length.
Every ordinal in the suffix from a configuration
has rank at least the current length of its frame.
For an immediate ordinal this is equality, and in
a recursive suffix use nondecrease and induction.

To show no repetitions, induct on the number of
phases and split the ordinal list into the first
phase and the recursive suffix. The first list is
empty, singleton, or a scratch/output pair with
different flags. In the stopped branch the suffix
is empty. Otherwise an ordinal in the first phase
is strictly below the successor length of its
frame. An equal ordinal in the suffix would
contradict the suffix rank bound at that frame.
Hence the two lists are disjoint and the entire
list is duplicate-free.

This proves target distinctness for each single
lower search, including its last refused write.
Across callback continuation one also needs the
snapshot preservation of record lengths and the
credit-decreasing continuation rule. Query-address
freshness and the finite rank embedding still
require separate proofs.
