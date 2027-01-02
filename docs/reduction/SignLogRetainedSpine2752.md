# Recover the lower equations along the picked pointers

For a successful lower return with ArchiveAt h p l s t and Picked
p l pairs t, write r = row p l, D = depth p l and W j = walk l r j.
At every j ≤ D the two pointers pairs j are occupied slots with one
common tag in frames 2 * W (j+1) and 2 * W (j+1) + 1.

At the top W (D+1) = 1. The root supplier is slot STEP/2 of frame dr 1.
Its existence follows from the nonzero cursor and the drawn field of
Shape. The partner belongs to the bucket of rootTag, which is the
supplier's own tag. Use tagged_mem' so that the equality survives.
Parity of STEP gives the left and right ordering. View keeps registers
17 and 18 and Picked identifies their values with pairs D.

Induct downwards from D. At j+1 the masked route bit selects the slot
of frame W (j+1), by walk_succ and walk_bit. Its index is internal by
walk_internal. Archive.parent gives both the stored parent equation
and the common tag of its children. Picked.trail.next substitutes
pairs j as those children. This proves the claim at j.

For every level 1 ≤ j ≤ D both children at pairs j are internal.
Indeed W j is one of the two frame numbers and count l / 2 is even.
Apply Archive.tagValue twice. Both moduli simplify to
LogHeap.modulus l (W (j+1)). For every 0 ≤ j < D the same parent
equation gives the node at chosen (j+1) from the two cells at pairs j.
This includes the first merge whose children are both tips.
