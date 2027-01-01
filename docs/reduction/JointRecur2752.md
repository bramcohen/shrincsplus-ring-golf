# Upper rounding without a separate certificate per case

Census 6.2.2.8.2, on d567274d44. Work in Uniform2752InteriorBandTargets,
opening Uniform2752InteriorBandValue.

```lean
theorem recurTarget_of_some (den front : Nat) (T0 T4 : Vec)
    (blocks : List BlockIn) (initial : List Nat) {x : Nat}
    (ev : value den front T0 T4 blocks initial = some x) :
    RecurTarget den front T0 T4 blocks initial

theorem recurTarget_iff (den front : Nat) (T0 T4 : Vec)
    (blocks : List BlockIn) (initial : List Nat) :
    RecurTarget den front T0 T4 blocks initial ↔
      (value den front T0 T4 blocks initial).isSome = true
```

The statement in InteriorJointClosure §3.2 admits a simpler induction.
Keep a binary relation between two lists, constructed only by pairing
the empty lists or adjoining related heads to related tails. Compare
the rational components to the casts of the natural components by ≤.
Lift this relation to vectors, then twice more to lists of key and
payload pairs by requiring equal keys and related payloads. The order
and multiplicity of keys are preserved. A pointwise lookup comparison
alone would lose duplicate entries at the mixing sum.

Prove once by induction that paired lists support related maps,
concatenations and left folds, including different accumulator types.
They also support indexed reads with related defaults and zipping
against a common list, stopping as soon as either input is empty.
Searching by key returns either two failures or two related first
matches. In particular the right child uses the same fallback branch.
Inserting a change therefore takes the same branch on both sides.
If the key exists, both maps append at every occurrence of that key.
If absent, both append one new singleton. Neither sortedness nor
uniqueness is needed.

For advance, compare both components after each entry. All six
coefficients are naturals. Max preserves the comparisons, and the
new contribution uses the first components for both output lanes.
Multiplication needs only the nonnegativity of the common coefficient.
For mixing, use the paired extra vectors and their equal change keys
to read identical weights. For scaling a component a ≤ n, divide by
the same nonnegative denominator d. When d is zero both quotients
are zero. Otherwise n ≤ ((n+d−1)/d)*d by the remainder bound.
This gives the ceiling after casting, including at d = den * front.

For a flag, pair the changed advances and local advances separately
and append. On the first date prepend the plain advance at key zero,
mix over the common indexed list, round, and discard both change lists.
Otherwise round the plain vector and every extra vector. Fold these
related flag results into the block using the change insertion lemma.
Both folds start empty. The outer fold starts with the two exactly cast
terminal vectors at keys zero and four. Read key zero with empty
fallback, zip with initial, and sum the weighted second components.
Each new weight is nonnegative, so the final rational dot product is
bounded by the cast natural dot product.

The evaluator tests only the residual change list. Success identifies
its result with that dot product. Use this result as the witness of
RecurTarget. Conversely any witness certifies success. No assumption
on the number of blocks, key ranges, denominator positivity or matching
vector lengths across different flags is needed. Success itself remains
a separate structural question.
