# Executing rows 45 through 2 with shared replies

## Approach

Start at a common primed machine state. Fix a reference reply
function h. Permit a second function g to differ except on
one-block packets whose first word has low byte 231 and whose
second word has a row field between 2 and 45 inclusive. Prove
that one row descent, including its final state, works for all
such g. Use the same row records and label source addresses in
every execution.

## Field bounds

At column i and row j let B = i*2^14 + j*2^26 + 256.
The seed call has serial B + 35*256. A pair starts at B + n*256
and each link uses its predecessor, ending at B. The site
invariant gives i < 2049 and n ≤ 255. Hence the part below
the row is at most 2048*2^14 + 256*256 = 33619968 < 2^26.
For 2 ≤ j ≤ 45 the word is below 2^32 and division by 2^26
followed by reduction modulo 64 gives j. This estimate permits
a carry into the site field. Only the row field is read here.

## Argument for the shared trace

The ordinary metadata prefix has no calls and puts the header
at address 4096. The header is a position shifted by eight,
combined by OR with 231. The frame preserves this address
throughout the descent. At each of the three hash sites, use
the port shape and the eight packet words starting at 4096.
The first word is still the header, and the second is the
serial above. Thus the same reply is written in either run.
The readback block is deterministic, giving exactly the same
state after the call.

Use the witnesses of the ordinary steps for all g. At the
call sites choose the post-state using h and rewrite the
post-state for g by the reply equality. Induct first on the
remaining link count, then on the remaining column count and
finally on the number of rows. In each induction the existential
state is chosen before quantifying over g. The arithmetic and
record invariants of SignLogCapChildRingBounds2752.md concern
that one state, so they need to be proved only once. Composition
and weakening of charges apply separately to each g.

For the installed tables in SignLogCapChildNamedCells2752.md,
the classifier reads these packets as other because the row
is at least two. They are outside the owner row. Projection
uses the same predicate on both tables, so it preserves their
agreement. After the shared descent, Row2.Output.label identifies
each live lane with the same source word at exit. Selection
and dispatch preserve the copied label lanes. The resulting
search states thus give the same load on all live sites by
SignLogCapChildQuarterLoad2752.md.
