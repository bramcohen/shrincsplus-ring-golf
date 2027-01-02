# Direct-gate reads cover the upper paid record support

For a physical upper paid query `q`, `PaidRow p l q` gives
`q.1 = 0` and a branch, suffix, or top row classification.
The classifier obtains a row by trying `htOfKind`, then an
offer address, then the owner place address.

If the HT branch succeeds, the packet kind is an HT first leaf,
repeated leaf, or Merkle node. These are tree kinds. The existing
`class_cell` result gives the low-byte condition for a direct
query, and a tree kind cannot have a scheduled chain class.

Otherwise, if an offer parses, its first word has low byte 4.
Together with `q.1 = 0` this is exactly the premise of
`DirectGate.offer`. If neither branch succeeds, any remaining
address comes from `posAddr`, which can only return a leaf
address. This contradicts the upper paid row. Hence

```lean
theorem paidRow_direct (h : PaidRow p l q) : DirectGate.Direct q
```

The successful paid extraction already obtains `heapPaid x.p l qs`
from `togetherPaid`. Return this witness in a stronger extraction
statement and retain the existing extraction API as a projection.
For a fitted physical trial, use `DirectGate.read` at each `q ∈ qs`
with the actual attachment, kept completion, and fixed-menu
witness. It identifies the trace reply with the reference reply.
Then `matches_paid_shift_iff` lifts this to a match on the actual
shifted table. This removes the separate whole-block agreement
premise from upper paid record transport in the fitted trial.
The identification of each physical row's tag and incoming
carry with the paid cascade remains separate.
