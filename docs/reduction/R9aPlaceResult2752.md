# A single result at every picked place

In SignerLog.Reader.Replay, fix sk, m, h, mark and a pair as in R9aTraversal.

```lean
theorem pickedVisitEq
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (sa sb : Salt) {b : BitVec 256}
    (l : pick mark a = some p) (r : pick mark b = some p) :
    evalWithAnswerFn h (visit sk m sa a p) =
      evalWithAnswerFn h (visit sk m sb b p)
```

Obtain the boot witness once from topAgreement.returned. Use pickedPresence
in each direction. Two values of Option Unit with equivalent presence are
equal by the two constructors and uniqueness of Unit. The three upper
flags for the same place agree by definition since only the owner takes
the ticket. Thus the composed outcomes agree, including the precise
failure stage. This proves equality of the results and makes no assertion
that the two call traces coincide.

Let successful sk m mark h p be the Boolean decision of the proposition
that some ticket is a Witness at p. This gives

```lean
theorem successful_iff
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (sa : Salt) (l : pick mark a = some p) :
    successful sk m mark h p = true ↔
      evalWithAnswerFn h (visit sk m sa a p) = Sum.inr ()
```

Forward, transport the witness result by pickedVisitEq. Backward,
use the given ticket. With no picked ticket the existential is false.
The maximal plan is planOfIndexed on this Boolean map. Extract its
witness premise by Boolean reflection, and use retainedIndexed with
the same returned boot. Its failed field is exactly the original visit
failure at the tested index. Thus each such failure rules out every
successful ticket sharing the failing address, even at another place.

For a prescribed retained map require only that each true entry belongs
to successful. Reflect membership to get witnesses, then use the same
construction. This is a subset condition on the actual retained set.
It does not authorize replacing that set by the maximal one in a count.
