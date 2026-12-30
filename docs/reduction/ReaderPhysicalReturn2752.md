# Recover control from the reached callback return

The callback need not be injective on whole states. Only three
observations matter for ReaderPhysicalFlags2752. They can all be
taken at the typed return i in Reached, even though OwnerView is
at the earlier callback state s.

For the flags and the child words apply Done.frame to each cache
cell. The entire 64-byte slot lies in [0x80000,0x100000), disjoint
from the callback write ranges. The nonzero test uses offset 56.
For each half child use quarter_word32 at offset 48, which reads
one of the two halves of that same preserved 64-bit word. Cold
cell contents need no validity assumption for this memory equality.

For the selected roots, fix any owner R and work down the path
in decreasing order of m starting at D = OwnerPath.top. At m = D
both observed pairs are x17 and x18, restored by Done.snapshot.
At step m+1 to m, use the induction hypothesis to substitute the
chosen pointer. OwnerView.allPairs and PairAt.choose at m+1 give
an occupied record at ownerIndex K R (m+1). The index bounds from
ownerRange and At.addressBound put the entire 32-byte cell in
[0x104000,0x800000). Hence Done.frame gives equality at offset
16. This single word determines both Lower.children. Applying
observed_next on both sides advances the induction. At m = 0 the
same occupied-record argument applies once more to the chosen
tip. Both ownerHalf pointers are therefore preserved. This proof
runs at every owner, independently of the submitted row index.

Record the observations at i by a relation Snapshot.Returns:
the hot tests, the half child reads, and the selected pointers
of r agree with i. Compose two such relations through a common
return state and apply Vectors.controlOfFlags. More generally
the two return states need agree only on these observations.
The construction also gives a prefix to i from the first seek
and arrival at i from the paid state, on the actual hash.

```lean
theorem Snapshot.returnOfRealized (real : r.Realized sk q) :
    ∃ i, r.Returns i ∧ Issue.Opening.Typed i

theorem Vectors.controlOfReturn (left : a.2.2.Realized a.1 a.2.1)
    (right : b.2.2.Realized b.1 b.2.1)
    (x : a.2.2.Returns i) (y : b.2.2.Returns i) :
    Vectors.SameControl a b
```

This removes the need to reconstruct the state before the callback
from a replayed return. It does not identify the search start or
the loaded higher inputs of arbitrary realizations across tables.
