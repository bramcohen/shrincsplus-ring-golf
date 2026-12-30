# Matching half ranks to retained quarter nonces

A square rank has two uses. The record number selects two half
ranks. Each selected half rank selects two quarter nonces. Both
lookups read the same table beginning at 0xffb400, with byte index
twice the source rank plus the side bit.

## First lookup

Use the three input bounds from ReaderPhysicalCapacity2752. The
corresponding output bounds for a half are 25, 17 and 15. The
existing menu bounds give 25. For 17 and 15, check the first
548 and 422 bytes of the submitted image table. Factor out the
drop of 84 blocks by SquareTable.skip, then check the byte
inequalities using List.all on a bounded prefix. Convert each
individual initial read with initialState_sign_getByte_data. No
enumeration of the input states is needed.

At a retained TipRead, the offset word is 32*n. Cached.Valid.table_nat
thus gives index 2*n+i. The address is in the preserved high region
and the byte agrees with the actual initial image by transitivity
through the callback. The slot address is 0x80000 + 8192*o +
64*(20+25*i+k). Comparing this to Cached.Valid.half_nat for the
selected pointer identifies k with the byte, without making any
inference from equality of labels. This proves the profile bound
on k.

## Second lookup

Strengthen HalfBorn at its witness state b with

```lean
Signer.MenuMiss.nonce b k.val 0 = l.val ∧
Signer.MenuMiss.nonce b k.val 1 = r.val
```

These are the two indices used by fillBothBorn. Between its entry
and the post-link state used by completeBorn, apply Frame.nonce_eq
to the initial frame and to the frame through the quarter links.
This also works for quarter hits. Growth keeps the original b.
Its KeptCopy from the first seek preserves the high region, so
SquareTable.initial and commonNonce identify these child indices
with Width.coord k false and Width.coord k true. The existing
linkedReads proof gives the addresses of precisely these children
at the retained state. The two child slots remain live by HalfBorn.

## Combining the lookups

For a realized snapshot r, any owner o and t < 2, take the actual
pointer from OwnerView.halfPointer. Apply the first lookup to turn
its k into i : Rank p t. The address and membership give the first
clause of linked. For each b, the sector Width.child t h b decodes
by subtraction, division and remainder to side t and bit b. Its
nonce is Width.coord i.val b by the definition of branchCell.
The second lookup gives both conjuncts of the remaining clause.
Consequently

```lean
theorem Snapshot.covered (r : Snapshot p) (real : r.Realized sk q) :
    r.Covered
```

and pickExists ensures the pointer rule selects a present rank at
all six sectors. This is a statement about pointers within a single
witness. Consistency between different returned offers is a separate
question.
