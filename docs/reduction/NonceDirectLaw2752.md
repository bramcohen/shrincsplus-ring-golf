# Direct column law by two exchanges (R.14.1)

This transcribes the counting part of ReaderRoomMarginal2752 against
RoomDirectLawConsumers2752. Work separately at every pair of halves.
For X = Tables D let E be the full finite space, coins : E → Coins and
orig : E → X. A coordinate system consists of

    split : E ≃ B × X
    coin : B → Coins
    mask : B → X → D → Prop
    physical : B → X → X
    install : Equiv.Perm (B × X)

where B can hold the tickets, reserved prefix, seed, salt and ordinal.
Require coins e = coin (split e).1. For all b h z put A = mask b h and
g = overlay A h z. Require mask b g = A and
physical b g = overlay A (physical b h) z. Finally require

    (coins (split.symm (install (b,h))), orig (split.symm (install (b,h))))
       = (coin b, physical b h).

These equations will be used without any restriction to live rows.
For each pair i j let C i j be such a system for orig e = original e i j.
The theorem directLaw gives Nonempty (ColumnLaw P coins original)
assuming on each live u that mask at split u.val equals P.mask i j D u
and physical there agrees with P.fixedTable i j D u off that mask.

Proof. The sample is overlay A (physical b h) z where (b,h) = split e.
The two live equalities give live_eq pointwise by cases on membership.
On B × (X × X) exchange h and z at A, using swapOverlay. This map
is involutive because the mask at the new h is still A. Reassociate
to (B × X) × X, apply install to the first factor and leave the
second table unchanged. Transport via split at both ends. The resulting
permutation p of E × X satisfies

    (coins (p w).1, orig (p w).1) = (coins w.1, sample w.1 w.2)

by the installation and physical identities at the exchanged table.
For any target (c,y), restrict p to the corresponding source fibre.
Its image is the original fibre times X. The inverse forgets the
subtype proof, pairs with the spare table and applies p.symm. Both
composites are identity by the two inverse laws and subtype extensionality.
The product cardinality gives exactly ColumnLaw.law, even when the
original fibre is empty. There is no cancellation of a possibly zero
cardinality. Neither exchange is required to preserve eligibility.
