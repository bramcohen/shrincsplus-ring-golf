# Read the actual fill at a linked pointer

W21.184 at 8d36eaf95 follows NonceOwnerMenu2752 on reads at
a common rank. For a : r.AtOffer x v i use zeros =
physicalZeros x.sk x.h p. If r.linked o h m ptr then prove

~~~lean
∃ f, AtRank x.h zeros o t m f ∧
  load v (ptr+24) = f.node x.h (degree r.before 0)
~~~

Repeat Snapshot.readRank at this ptr with r.realOperands a.real.
Use both live children from linked and readQuarter on each.
halfRank supplies AtRank for halfFill. Identify ptr with the live
slot in linked and compose Unchanged.mark with History.halfStored.
For 2 ≤ t.val at a live r.quarter o h m use quarterRank directly
on the same operands. For Q the address of that slot, obtain

~~~lean
(∃ f, AtRank x.h zeros o t m f ∧
  load v (Q+24) = f.node x.h (degree r.before 1)) ∧
  (v.getWord32 (Q+48)).toNat = (cell o h m).2.val
~~~

Apply History.quarterStored, then transfer the load and nonce
with Unchanged.mark and Unchanged.nonce. Neither argument
identifies the actual pointer with a classical choice.
