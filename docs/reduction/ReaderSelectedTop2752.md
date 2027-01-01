# Compare the selected HT2 marks

W21.141 applies the HT2 step of NonceUpperMarks2752 at 2de81d303.
For the two actual reached receipts use the following statement
in ReturnChoice.Source, with the At projections at the same q.

~~~lean
theorem Receipt.At.topSelected (al : l.At s w m q z) (ar : r.At s v n q y)
    (left : s.Reached D w m z) (right : s.Reached D v n y)
    (hb : Bank.book ⊆ D)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (pl : PaidKept l.x) (pr : PaidKept r.x) :
    ∀ i, i < 22 → selectedWords .ht2 (l.stop .ht2) (r.stop .ht2) i
~~~

Apply TopReplay.trueLeaf at both Fits using their two attached gates,
Keeps and CoeffAt. Signing.menu only updates payload. Thus pack applies
on both sides and the lists of leaves agree before any root is selected.
Rewrite each payment key and oracle using At.sk and At.hash. The two
leaf indices coincide by At.shared.place and are below 412. Apply
Signer.HT3Coeff.leaf_eq backwards to identify the two ideal leaves.

Use the position equation in TopRun.field from the actual head via
stages.two.address and Retained.topIndex on both sides. This gives
the same word at 0x1100 by BitVec.eq_of_toNat_eq. For i below 22 let
k be Reveal.Top.width i minus one minus the left digit, in naturals.
Since width is 42 or 43 this is strictly below Top.width i. Apply
Launch.topRun and TopRun.marks on each side at i and k. Rewrite the
right stored node to the left one using the leaf equation and align
the leaf positions. Stored supplies the two low words and the high
word. The index equals Reveal.Top.mark by unfolding offset and mark.
The right digit need not be compared in advance.

PaidKept cannot simply be read from ScanB. The latter keeps TopBank
at the current state while PaidKept asks for BankFrom tree old. A
bound on the current word alone would permit a different old word.
The producer in NonceUpperMarks2752 instead uses ScanKept along the
execution. This lemma does not assume every At receipt is produced
by that strengthened construction.
