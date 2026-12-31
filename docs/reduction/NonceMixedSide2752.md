# Legal ranks at a menu side

This is the bounded-rank part of ReaderPhysicalPreview2752 at
62e02bb5d with the full-vector hypothesis of ReaderPhysicalSynthetic2752.
For OrdinaryRows x a and History x.h x.p a L s take the Entry at a
tip state z with frame F, base B and count N. Given N < tipLimit h,
the height size equality and i : Fin 2, let g = OwnerMenu.args z F B N.
For any k : Fin 25 with (s.getByte (g.table i.val)).toNat = k.val,
the target is

~~~lean
k.val < (width x.p).length ⟨i.val,by omega⟩
~~~

The ordinary log gives the front. Compose Front.tableHigh with
the history copy's tableHigh. By Entry.valid.table_nat the table
address is 0xffb400 plus g.off.toNat / 16 plus i.val. The offset
is 32*N without wrap by Entry.count. Thus the address is the word
of 0xffb400 + (2*N+i.val), and SquareTable.bounded yields the claim
at each of the three heights. The key equation itself is the one
used at Sides.turnBorn, before any pointer is selected.

For the two child indices use SquareTable.preserve on the same
high-memory equation. This gives SquareTable.Correct s, namely
the nonce at k and side b is Width.coord k.val b. Both facts
refer to the left state only. No successful endpoint is needed.
