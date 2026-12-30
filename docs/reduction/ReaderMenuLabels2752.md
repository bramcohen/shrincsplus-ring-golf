# Closing the last two verifier rows

In Retry.A5.Cache let HalfCells L o P mean that for each boolean
b the pointer P b names a live half of owner o and side b. More
precisely there exist a bounded owner with value o and an index
below 25 for which halfSlot is in L and its address equals P b.
Assume the following data for a retained offer r at state s.

* History x.h x.p a L s from the initial physical seek a
* OrdinaryRows x a and a Front ending at a on the left
* HalfCells L x.rowIndex (halvesAt x s)

The conclusion is

    RingWalk.labels r.a r.wire x.h =
      (tipNode s (halvesAt x s false), tipNode s (halvesAt x s true))

## Obtain two levels of operands

For each b, History.halfRead supplies the loaded half with operands
equal to the current loads of the two quarter children at P b.
Both quarter pointers name live slots of the same owner and side.
For either child c, History.quarterRead gives its nonce below five,
equal to the low metadata word, and the loaded quarter with operands
at row(o,b,c) and row(o,b,c)+32 of a. This argument is pointwise in
the two sides, so never requires a globally fixed menu index.

## Assemble in verifier order

Use OrdinaryRows.read on the retained offer, the carried Front and
History.copy. This identifies the header, owner seed, both degree
bytes and selector bytes, and reduces the labels to descend at one
on the parent of the selected two ordinary loads. Denote the route
booleans by I,J and put Q c = Row.quarter.child s (P I) c.

At row one, apply Loaded.parentAt to Q J using quarterBases and
quarterTag with the selected nonce from ReaderMenuFields2752.
Apply Loaded.siblingAt to Q (!J) using the other base, digit one
and mark one. By orderAt the ordered value is exactly the roots
of Q false and Q true. These are the operands of the selected half.
At row zero, apply Loaded.parentAt to P I using halfBases and
halfTag. Apply Loaded.siblingAt to P (!I) using digit zero and mark
zero. A second orderAt gives the claimed pair. The two steps are
precisely the successor and zero equations of RingWalk.descend.
