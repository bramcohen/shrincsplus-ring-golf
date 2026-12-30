# Selecting physical slots before the secret is expanded

Use the Vectors interface of NonceCount2752. All fields of a
selected slot must be projected from the same reading. Selecting
a new witness subject to an extra predicate may change the reading,
even when the predicate follows from every successful match.

For a fixed place p, predicate keep on Reading p, and slot s, define
a pair of observations. If keep has a witness, take the choice of
that exact existential, with key, hash g, and snapshot r. Return

```lean
(r.block True r.pick).observe g s
```

Otherwise return the empty list and no selection. Use matchesAt L p
for keep and the same position lookup as Vectors.lookup. The first
projection equals Vectors.lookup. Indeed neither the live set nor
the fill function depends on the chosen indices. Splitting the slot
decoder reduces this to definitional equality.

If the place succeeds and the decoder returns a column, the second
projection is some label in the first list. Use Snapshot.selectedRank
at the chosen reading. It returns a rank which is present and has
the correct physical pointer. It belongs to the filtered live set,
hence to its list enumeration. The selected label is the image of
this very element under the same degree map. This works also with
duplicate labels. Only the subsequent activity test uses nodup.

Use the second projection for VectorRequests.chosen. Leave the two
request lists and read functions as separate fields with their
existing dependent types. At a place where L p = M p, the predicates
matchesAt L p and matchesAt M p are equal by function extensionality.
Rewriting this equality before choosing gives equal success, lists
and selected labels at that position. The raw request lists need not
be equated. With off-place equality of the hidden test this yields

```lean
theorem VectorReads.agrees (u : VectorReads L) (v : VectorReads M)
    (eq : L p = M p)
    (hid : ∀ s : Slot, s.p = widen (packed p) → ∀ es, h es s ↔ k es s) :
    Supplier.Agrees p u.requests.cache v.requests.cache h k
```

This reduction is conditional on equality of the local ordered
vectors. It leaves the active-column reconstruction question open.
