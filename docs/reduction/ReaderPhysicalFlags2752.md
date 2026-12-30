# Read discrete controls directly from owner memory

At the physical offer, Evidence.view already constructs a Book on
the two arranged states. Retain its cache.left field in OwnerView.
For every slot x, membership in the retained set is then exactly the
nonzero test of the 64-bit word at addrOf x + 56. This determines
the set in both directions, even at never visited slots.

Compare two realized readings at one place. Require only these
equalities of the resulting states.

* For each owner and slot number below 70, the two flag tests agree.
* At the address of each hot half slot, the two child words read
  by Row.quarter.child agree on each side.
* The two ownerHalf pointers agree at each owner and side.

The slot addresses agree definitionally. Their owner values agree
even if the proofs of the two height bounds were different. The
same holds for the quarter slot constructed from a rank. The first
test therefore gives equality of quarter membership and of half
membership. Transport a linked witness using its very same physical
address and half number. Transport each child membership by the
first test and its address check by the second test, justified by
the retained half witness. Reverse this argument using hotness from
the first test. This identifies present at every rank. For a half
pointer apply the same equivalence after substituting the third test.
For a quarter pointer the parent pointer is a hot half address by
pointerLive, so the second test applies there too. This identifies
matchesPointer as predicates by extensionality. Substituting before
the existential choice identifies pick, with no uniqueness or
ordering hypothesis about the selected rank.

The result has the following form in Nonce.Count.

```lean
theorem Vectors.controlOfFlags {p : P} {a b : Reading p}
    (left : a.2.2.Realized a.1 a.2.1)
    (right : b.2.2.Realized b.1 b.2.1)
    (same : a.2.2.SameFlags b.2.2) : Vectors.SameControl a b
```

The flag and child fields also follow directly when the two memories
are paired for the same set by Cache.Paired. Its live payload gives
the common address by Payload.children. No equality of the remaining
payload or of cold child words enters the argument. This reduces
control comparison for successful readings to a memory projection.
It does not establish a successful return in another execution.
