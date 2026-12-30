# Retaining the actual leaf capacity and table bytes

The bound of 616 in Heap.Bounds is insufficient for the taller
profiles. For instance, a proposed leaf index 289 meets that bound
but its square index pair begins at (17,0), outside a width of 17.
Keep the exact final allocation in the same invariant as the capacity
of the first pair of interior rows.

## Allocation

In the A5 namespace use

```lean
def tipLimit : Height → ℕ
  | .four => 616
  | .five => 274
  | .six => 211

theorem allocatedTips (nodes : Nodes (caps d) 1 0x104000 s)
    (lo : d.count ≤ j) (hi : j < 2*d.count) :
    limitAt s j = beginAt s j + 32*tipLimit d
```

Write j = d.count + r with r < d.count. Strip the first four,
five or six levels of Nodes, respectively. The last level begins at
16, 32 or 64 and has precisely the corresponding tipLimit. Apply
frameInterval at r using the matching tail of FitsRows for the
address bound. This avoids inspecting the allocation separately
for each of the 112 leaves. Add the displayed equality as Spacing.tips.
In Spacing.move both endpoints are unchanged since j is positive and
below twice the owner count. Thus the equality survives every update.
At a tip with room the occupied count times 32 plus beginAt is endAt,
strictly below limitAt. Cancel beginAt and divide by 32 to obtain
the strict bound on the record index.

## Carrying the table

In the tip branch of OwnerBorn retain Stores.Menu.High s now, with s
the state at entry to the tip and now the current state. For any
Origins and Growth from a state u to v, the old history and the
advanced history share a first seek state. Their KeptCopy.inputs
therefore agree at every address at or above 0xff6000. This gives
High u v, which initializes the new field and composes with all
previous high equalities when the ledger is remapped.

Include the bound on the tip index and High s now in TipRead,
immediately before the root query. In particular the two selected
pointers are computed from the table bytes at the retained callback.
The same high memory agrees with the sign input by the ordinary
front, using the scan carry, the ring preservation, retry preservation
and the history copy. The table offset in OwnerMenu.args is 32 times
the record index. Hence side b of record n reads byte 2*n+b of the
initial table. These two facts allow the sharper byte checks to apply
to exactly the record used by the signer.
