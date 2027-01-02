# Key queries pass through every paid lower search

Keep the low word invariant in SignLogA5Groups. Strengthen the
internal list predicate pointwise by the disjunction w0 mod 4096
equals zero or w0 mod 256 equals one. markAllowed already proves
the first branch, and groupListFacts proves the second for the
PRF call. Concatenation, the induction through groups and traceLength
preserve the strengthened predicate. Project the original exported
installedQueries from this result.

For a query classified pkMerge, pkRepeat0 or pkRepeat1, its row is
none by hG. It cannot satisfy the new disjunction. The first word
of a merge has residue 512 modulo 4096 and either repeat has residue
2560. These facts also follow by splitting classifyWords. Conversely
a PaidRow query has a nonempty row, so is never such a key packet.
For reuse of matchModels, PaidRow implies permitted. Its address is
already fixed. If the first word were 3 then classifyQuery would
be framed or other, never an offer. Thus offerOf is none by
offerOf_class and neither htOfKind nor placeOf supplies a row.

Take an actual Entry and launch. Repeat readHeap with togetherPaid,
using entry_callbackPaid and projecting its heapPaid to heapAllowed.
The actual builder list has the strengthened header predicate by
applying the new installed list theorem to itself. The setup is
silent. The paid list after setup excludes every key by its row.
Pass recurrence through the three trace prefixes. As in readChain
a zero result gives failure with recurrence, and a successful
result passes recurrence to the next caller. At the last payment
a failure with recurrence is impossible, so a putative key call
must recur in the owner execution. This argument only uses the
successful reference top, not success of the other signing call.
