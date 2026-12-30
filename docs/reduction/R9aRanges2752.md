# Separate opening bounds in the paired traversal

Strengthen the witnesses of R9aDeep2752, R9aSeeks2752 in place.
At Down h d k s t u v retain both implications

    RowInput d (k+1) s → RangeResult s u k
    RowInput d (k+1) t → RangeResult t v k.

Keeping the witnesses in this induction avoids an unjustified
identification of endpoints from two existential prefix proofs.

## Serial and column induction

As in SignLogA5RingRange2752, take the unilateral range predicates on
each execution. The two calls return the same root value but need
separate constraints on saved words. A seed starts with SerialBound
45 35. A pair starts with SerialBound j n at input radix 131. A link
takes SerialBound j (n+1) to SerialBound j n. Apply seedBound,
pairBound and SerialBound.link at the actual output states. In
firstCall each side has Preserves by its off-packet frame and unchanged
memory during gather. For a nonzero guard the seed clause of
ColumnInput gives row 45, and Site.choice gives n = 35. For zero the
pair clause and gather give radix 131. The shared branch test is the
zero equivalence of AlignedAt.

In serialRun keep SerialRun on each side with the same b and n.
Running.serial transports the serial equation to the right.
Apply serialZero to both final turns, and serialSucc to the two local
turns, holds, off-packet frames, link bounds and recursive hypotheses.
Use the two separate skip premises for the exceptional unary serial 34.
The guards themselves may differ. The proof needs neither equality
of capture tags nor equality of saved siblings.

In oneColumn apply each SerialRun to that side's own path pointer and
skip, then use saveBounds. Keep x29 and x31 unchanged on each side
throughout fillColumns. In its successor case, ColumnInput for the next
column inherits seed and skip along these equations. Obtain the pair
radix from the previous nonempty ColumnsBound, or from the original
input using the zero-column identity. Apply columnsSucc independently.

## Rows and initialization

Apply rowBounds twice, at the corresponding Tags. Rewrite the right
degree by Fixed.cap when forming the right ColumnsBound input. In the
descending induction, zero is rangeZero and each successor uses
rangeSucc with the old InRange and LastDigit preserved by the local
frame and the local RowResult.radix. At k = 44 the two copy theorems
and Row2.Outputs yield RingFields for every profile on both sides.
The individual premises come from legal_owner, decoder45 and metadata
coverage. Each KeptCopy.inputs.triple preserves its own bounds to seek.

For the opening choice banks above 0x800000, metadata outside,
row Frame and Row2.Output.other preserve every word through clear.
seekHeaders preserves that interval, as do pay, decode and install.
Transport nextBank from startup through these equalities. Held keeps
these banks and RingFields up to each callback. Thus Prepared.typed
can be applied independently with each side's own owner row, links,
siblings and menu bounds. No assumption about a preceding physical
selection is required.
