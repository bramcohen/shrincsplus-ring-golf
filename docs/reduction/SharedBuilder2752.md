# Transport all three builder outputs with one comparison

Use SignLogA5Triples2752 at 8410d0eee with its namespace and
opens. This supplies the reindexing step in NonceUpperAcross2752
given the per-leaf equations of NonceBuilder2752. The two
physical traces may use different keys.

## Statement

```lean
theorem Shared.reindex {l : Layer} {I J : Inputs}
    {t v : MachineState} (left : Shared l I t) (right : Shared l J v)
    (tree : t.getMem 0xb2008 = v.getMem 0xb2008)
    (cells : ∀ f, f < leaves l → ∀ k, k < 9 →
      t.getMem (source f k) = v.getMem (source f k)) :
    ∀ w : MachineState, Shared l J w ↔ Shared l I w
```

Write E for I.tree = J.tree, by composing left.1.symm, tree and
right.1. For f,hf,k,hk write C f hf k hk for I.triple f k =
J.triple f k, by composing the inverse of left.2.1 f hf k hk,
cells f hf k hk and right.2.1 f hf k hk. Given a proof for J
at w, compose its first equality with E.symm and its cell
equalities with the corresponding C reversed. Take the last
field directly from left.2.2, which mentions no machine state.
In reverse use E and C forwards and right.2.2. Thus the same
comparison works for the right physical output and both model
outputs without comparing the models' other memory.

Full equality of Inputs would be too strong. Take both trees
zero and both arrays zero except J.triple 0 9 = 1. A state with
zero memory witnesses both Shared predicates and both comparisons
hold by reflexivity. The two arrays disagree at column 9.

## Obtaining the comparison

Fix a single transported member, raw table r and matched ordinary
hash H. For each reached stage use its own seed equation and
tree bound from NonceBuilderInputs2752. At a common place the
treeNumber equations and BitVec.eq_of_toNat_eq identify x11.
Compose the first Builder.tree, this equality and the inverse
second Builder.tree to get tree. Apply builderAcross with both
CoeffAt and both Scheduled proofs at r,H to obtain cells.
This step uses the actual matched ordinary table on both sides.
The seed equations are separate. Neither secret equality nor
equality of the entire hashes follows.

Use the two reached entries for this comparison, before assuming
a successful right search. From the common initial target and
the public search suffix in NonceUpperAcross2752, eligibleResult
transports a successful left result and its carry. Use that carry
as the next common input at ht1, then ht0, and finally at the
ring. The right setup remains under the right hash throughout.
If both heads are already retained, stageAt on each side supplies
the archives directly. These are distinct uses of the comparison.

## Column scope

At a fixed usable exterior, the inverse link supplies the member,
table, spare and suffix before either column is chosen. The
template calculation in [AuditJointPopulation](AuditJointPopulation2752.md)
gives a single recordAt and deep layer for that member. Both
fullGate updates preserve its upper family and labels. Therefore
the predicate and value tests in UData.ans use the same data at
every history. At a prescribed upper cell apply the TableWord
conjunct of placement on each side to identify both installed
words with the family word. This does not compare free cells.
No assertion about distinct exterior members follows from these
column equations. For those comparisons the common raw and
observed projections, scheduled reads and initial targets must
come from the relevant payment witnesses separately.
