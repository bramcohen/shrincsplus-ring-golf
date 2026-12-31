# Installing the comparison at each probe

This specializes the two side argument of ReaderPhysicalCold2752 to
NonceSideReads2752. The input for bothBorn is

~~~lean
def ProbeReads (q z : Hash) (p : Place) (g : Args) (o : Fin h.count)
    (L : Finset (Slot h)) (s t : MachineState) :=
  ∀ {M : Finset (Slot h)} {u v : MachineState},
    KeptCopy s u → KeptCopy t v → Cache.Growth q p L M s u →
    ∀ (i : Fin 2) (k : Fin 25), (u.getByte (g.table i.val)).toNat = k.val →
      SideReads q z p o i k M u v
~~~

For the original case move MenuData using both copies and apply
SideReads.single. For the mixed case fix g to OwnerMenu.args at
the original Entry with the count bound N < tipLimit (height x.p).
Transport MixedData with both copies and the original History by
Growth.advance. The current key and this history give mixedSide
using snapshotSize. Apply mixedReads with its two conclusions.
The owner o is the bounded owner from the actual call. The header
and quarter membership conditions remain inside SideReads.

For turnBorn choose k by size.half_index. Use the predicate at the
identity copies and Growth.stay. The high comparison gives the
right key. After Probe.test move the selected SideReads by the two
heap copies and the existing left Growth.stay. The hit uses two
reflexive paths, and the miss uses fillBothBorn. Run finish with
each hash. The second turn uses the predicate precomposed with
both Advanced.copy proofs and the first Growth. Use the same
precomposition for the setup spill at the enclosing entry. The
length and cache conclusions are exactly the existing ones since
composition cancels the credit at the intermediate cache.
