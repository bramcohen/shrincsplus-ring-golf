# Expose the actual carry for the owner seek

W21.191 at 7e88b4f08 specializes the carry part of NonceTopAudit2752
and NonceUpperAcross2752 to a pair of reached receipts. The
calculation is already inside paidComparisons, where it discards
the final carry. Expose it before using any owner agreement.

~~~lean
theorem Receipt.At.ownerCarry (al : l.At s w m q z) (ar : r.At s v n q y)
    (left : s.Reached D w m z) (right : s.Reached D v n y)
    (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (tl : l.Calls) (tr : r.Calls) (same : l.Shared r) :
    (result l.x .ht0).2.2 = (result r.x .ht0).2.2
~~~

Keep the top fields, upper Won proofs and this equation together.
Use commonTop and passRead for the two full passes, then topFields
and the launch targets. At each layer setupBuilder supplies
CoeffAt and Scheduled and directReads gives SearchPublic agreement.
Apply commonWon at ht2 with equal initial inputs and at ht1 and
ht0 with the previous second projection. Project the second
component of the final equality for the displayed conclusion.
This is the common LocalSeek carry needed by NonceMixedReached.
Activity follows separately by rewriting Reached.kept with At.place
and the kept equality of Fits.
