# Which payment accounts for an earlier raw pick?

Use SignLogFailureReplay2752 as the common source for the upper-stage
argument in R9aSharedFailure2752 and the nested-address argument in
R9aHistorySeparation2752. Preserve their public names in
Alias29.U2752.SignerLog.Reader.Replay. The new common statement is

```lean
theorem apartOfFailures
    (source : ∀ e ∈ fs, ∃ sa a,
      evalWithAnswerFn h (visit sk m sa a e.1) = Sum.inl e.2)
    (fresh : fs.Pairwise fun x y => ¬ addrEq y.2 x.1 y.1) :
    fs.Pairwise apart
```

Here sk, m and h are fixed, and the histories have type History Place.
The theorem does not require a successful top computation or a
matching digest pick. In particular it does not use owner replay.

## Common proof

The address classes of an entry are the suffix classes of lengths one,
two, three and four according to its failing stage. They are nested
when they meet. The failing upper stage depends only on its suffix,
because all earlier checks and the failed check read at most that
suffix. This is upperSharedFailure, proved by evaluating the three
flags of the composed visit. It allows arbitrary salt and digest on
the second execution.

Fix entries x and y, with x newer. If a place belongs to both classes,
fresh excludes the case where x itself belongs to the class of y.
Consequently x has a strictly shorter suffix than y and is an upper
failure. Replaying that failure on the source ticket of y forces the
same failure stage, contradicting freshness. This proves failuresApart.
Apply it at each head against the tail, restricting source to the tail
for induction. Pairwise disjointness gives coverUnique by separating
the head from every tail member.

EstablishedPhys supplies source by establishedPick and freshness by
the successful selector at each head. The recorded scan supplies source
by Trace.ledger and Ledger.source, projecting the indices away using
Ledger.entries. Its freshness is Trace.separated. This proves
Trace.apart on the recorded branch and establishedApart on R9a.

## A unique paid index

In Alias29.U2752.SignerLog.CapIssue.Recorded take

```lean
(d : Ledger z h tag (visit sk m) i j fs L)
(tr : Trace z h tag (visit sk m) i j fs)
```

Then for any earlier pick at u < i of p the following holds.

```lean
∃ e ∈ L, e.1 ≤ u ∧ addrEq e.2.2 p e.2.1 ∧
  ∀ b ∈ L, addrEq b.2.2 p b.2.1 → e = b
```

Ledger.cover gives existence and the upper bound on e.1. Project any
second covering entry and e into fs. By coverUnique they have the same
place and stage. Both pick this common place, so Ledger.first bounds
their indices in both directions. Antisymmetry proves equality, giving
Ledger.uniqueCover even among entries later than u.

For Ledger.firstAddress fix e ∈ L. If a raw pick of any p with
addrEq e.2.2 p e.2.1 occurred at u < e.1, it would be an earlier pick
since e.1 < i. Its unique covering entry has index at most u and must
equal e, a contradiction. Thus e.1 is the first raw pick of its entire
failure class. The argument concerns the logged failure classes only.
It makes no assertion about whether the signer issues a signature
on a different hash table.
