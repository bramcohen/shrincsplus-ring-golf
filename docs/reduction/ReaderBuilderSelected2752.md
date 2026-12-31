# Discharge the selected marks premise for reached receipts

W21.153 applies NonceUpperMarks2752 and NonceOwnerBank2752 on
ceec330a5 with the exact production receipts from ReaderPaidProducer2752.

~~~lean
theorem Receipt.At.selectedMarks (al : l.At s w m q z) (ar : r.At s v n q y)
    (left : s.Reached D w m z) (right : s.Reached D v n y)
    (hb : Bank.book ⊆ D)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (same : l.Shared r) : l.SelectedMarks r
~~~

On each side use Reached.builderSetup and the receipt's own hash and
key equations for CoeffAt and Scheduled. At layer b, stageAt gives
builderInputs. The bound transfers to the x11 word by its natural
value and the selected leaf is in range by selectedBound. Use
bufferAt at this same layer for the builder, choice and buffer frame.
Apply referenceMark then MarkRead.move through the buffer, with
mark_nat and slot_lt for all three offsets.

By Shared.place both x11 words have the same natural value treeNumber
and both selected leaves have the same row. Thus the two reference
nodes agree at every valid d,j. Supply the three indices of
SelectedMarks using the left digits and Nat.sub_le. This removes
the marks field from PaidCells. The chain packet premise remains
explicit, and no conclusion about unrecorded choices is needed.
