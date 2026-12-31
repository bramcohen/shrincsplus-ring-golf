# One position per mapped packet

In Uniform2752.GiveUp.LogRows.Orders.TreeModel in
SignLogCapNondraw2752 use the following helper for both constructors.
Q is the existing implicit type variable.

```lean
private theorem packet_slot {A : Type} {xs : List A} (nd : xs.Nodup)
    (pkt : A ↪ Q) {i j : ℕ} {q : Q}
    (a : xs[i]?.map pkt = some q) (b : xs[j]?.map pkt = some q) :
    i = j
```

Invert the two option maps. Neither underlying lookup is absent,
and the two values have the same image q. Injectivity gives equality
of the values. The successful lookup equations give both bounds
and identify the ordinary indexed entries. Distinctness of xs now
forces the indices to agree. The success hypothesis matters since
two out-of-bounds indices would both return none. The two-element
list [x,x] also shows why distinctness is needed.

For unaryStep take xs from the successful child evaluation. For
joinNode take the first newCap entries of the two-child discriminator
at stopStep. In the first case slot_spec gives distinctness. In the
second use disc_nodup on both slot_spec results and pass to the
prefix. For either list a successful mapped lookup gives membership
in the packet range immediately, even without the index bound.

Let B be child.T or left.T + right.T respectively. At a current
packet slot t and earlier slot s with the same query, split at the
child boundaries. If s is inside a child, membership in its region
contradicts disjointness from the packet range. Otherwise both
positions are at least B. Apply packet_slot with i = s − B and
j = t − B. Adding B gives s = t, contradicting s < t. No use is
made of the converse of freshness or of truncated subtraction
below the boundary. The ask functions and all TreeModel fields
other than proofs are unchanged.
