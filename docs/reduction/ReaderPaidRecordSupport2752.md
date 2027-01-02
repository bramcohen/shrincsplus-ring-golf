# Reuse a paid upper record on its observed support

The existing `paid_covers` theorem takes agreement on the whole
paid block. Its physical reconstruction never uses that agreement
to produce the successful cylinder. It uses agreement only to
check whether the resulting cylinder matches a supplied table.

Keep the physical hypotheses of `paid_covers` through the
successful tree run, and omit its supplied block and full-block
agreement. Then there are a query list `qs` and opposite labels
`b` such that

```lean
paidHit p l t c (seenMap D p l x.h qs) b ∧
  ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
    readTarget (treeRun x.h u l).1 = (b i).val % newCT (layerNumber l).val
```

Indeed, the paid trace reconstruction chooses `qs` directly in
the successful branch of `togetherPaid`. Its paid-row witness
places every query in the paid block. The record is exactly
`seenMap D p l x.h qs`. The original computation of the
outgoing target is independent of the block subsequently used
to match that record.

For any block values `v`,

```lean
Cylinders.matchesBlock (seenMap D p l h qs) v ↔
  ∀ j : PaidCell D p l, j.val.val ∈ qs → v j = h j.val.val
```

For the forward direction, if the query of `j` was visited,
the record at `j` is `some` of that reply. For the reverse
direction, a present record entry forces visitation and pins the
reply to the same value. This also recovers the original
`paid_covers` API by specializing the support agreement to
full-block agreement.

Consequently the same paid trace and outgoing carry can be
used on an actual shifted reader block once the physical replies
are identified at the visited coordinates. No agreement is
required at unvisited coordinates. A two-cell logical example
is a record that visits only the first cell: every block with
the same first reply matches it, regardless of the second reply.
The physical reader still needs to supply the support agreement
for the actual recorded traces at each cascade layer.
