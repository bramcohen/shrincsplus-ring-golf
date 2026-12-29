# Partner rows from the installed lower seek

## Approach

Work in the isolated 65-word seek block, using the matched branch
at the appropriate index. Transfer a whole row at once. Allow a
partially consumed row and both batch and ordinary modes.

## Estimate

Computing a range takes at most 14 steps. A long batch draw skips
the label load and advances in four steps. Otherwise one step reads
the drawn label and at most 4n + 5 steps compare n remaining partners.
This bounds a row by 4n + 20 steps. No call is made. On the first
return from the parent the grandparent step is zero, so 21 steps
including resume suffice.

## Proof

The endpoint of the clipped range equals the current cursor plus
32n. Its span therefore licenses every comparison. The partner
lemma either returns to seek after all n comparisons, or stops at
the first matching label with both pointers in left to right order.
The only possible write is the original node's word at offset 24.
It holds the incremented step and cleared cursor on exhaustion,
or the original step and cursor past the chosen partner on a match.
The long batch case increments directly. This word lies strictly
inside the node array, hence outside both the route and the log.

For the initial grandparent, the inserted record is below the log
and above the node array. Its store preserves the node's parent
pointer and the grandparent step. Neither child store nor the
parent's match changed that step. Apply the zero draw with the
installed parent list start and record span. Transfer the whole
run through the same seek block.
