# Direct law for the lifted ticket space (R.14.1)

Take R = Tp (min 4 (Q - 2)), or any finite reserved prefix. Set

    S := Loc → BitVec 256
    A := Message → BitVec 256
    E := Rows T a D (R × Fin dk.N)
    U := Tickets T.p × Tickets (rawMass unpackCoefficients) ×
         Tickets (coinSample a).law.wt × R.

Use any base U → B and DecodedKernel ker with output S × A × Y
and Marginal.Flat ker. Let label e be the seed and salt pair decoded
from the tickets, table and last slot. Take any all-row mask

    M : Half → Half → U → S × A → Tables D → D → Prop

which avoids Gen (key i j) and with M i j t v (overlay (M i j t v h) h z)
equal to M i j t v h. For any live template P require only these
two identities on live e, with t the ticket tuple and h the table.

* P.mask i j D e agrees with M i j t (label e) h.
* Outside this mask P.fixedTable i j D e reads physical (key i j)
  at the raw ticket value, with auxiliary words label e and input h.

Then Nonempty (ColumnLaw P (coinAt T a D _) (originalAt T a D _
installationSeed sites)). Unshuffle each row to (t,h,slot). Compose
with splitSlots from NonceSlotMarginal2752. The first component is
(t,label e,ordinal) and the second h. In these coordinates apply
matching.perm of NonceGenuineSwap2752 to label and table only, using
Sum.elim to combine seed and salt and restrictions to separate them.
The inverse uses the same involution. Under the inverse split, the
new row keeps the tickets and has this new table by reduction.
Therefore originalAt at that row is physical by definition. Mask
stability and physical_commute supply the remaining full-space
hypotheses in NonceDirectLaw2752, and the two live identities supply
the live_eq premises. This proves the result for any extra dead rows.
Specialize the prefix and apply liftedRoom_of_columnLaw with the same
matching permutation, live, mask and fixed witnesses as in #593.
