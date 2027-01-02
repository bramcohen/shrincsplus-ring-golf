# RS-22 and RP-2. Interface for using a common checker

Work in Uniform2752InteriorBandSieveUpperRef. Leave the shared checker
implementation to RP-2. This bridge only consumes upper bounds on its
state values. Fix one positive i, one profile list P, one output
coordinate j and a candidate integer potential E on the gap indices.

```lean
theorem bestAt_le_potential (i j n low : Nat) (P : List (Nat × Tail))
    (E : Nat → Nat)
    (pay : ∀ e ∈ P, (levels i e.2).getD j 0 ≤ E e.1)
    (carry : ∀ e ∈ P, low ≤ e.1 → E e.1 ≤ E low) :
    (bestAt i P low n).getD j 0 ≤ E low
```

The scalar state for gap g has reverse index 128−g. Its options are
zero, terminal payment for each profile of gap g, and, if g < 128,
carry from gap g+1 with coefficient one. The carry option points to a
strictly smaller index. Repeated carry gives the second premise by
transitivity, since profilesFor uses gapList from range 129. Integer
potentials embed in rational arithmetic by casting both sides. The
sieve needs no extra implementation of the recurrence checker.

To prove the bridge, use the loop invariant that coordinate j of the
accumulator, read with default zero, is at most E low. The initial
replicated zero vector satisfies this for every j. Filtering ensures
low ≤ e.1 on each update. Combining pay with carry bounds the incoming
coordinate. The output of zipWith max at j is either their maximum or
zero when either list ended. Both cases preserve the invariant.

Thus no equality of vector lengths is needed. For example for
accumulator [5], incoming [] and j = 0 the output is zero, strictly
below max 5 0. Replacing the truncated fold by an equality without
length conditions would be false.

For partialRef with i positive, use a separate E M eta for each key.
Replace the best coordinate by E M eta low and keep the cutoff for
an empty profile. Multiply the bridge by the nonnegative bin count and
sum successively over low, eta and M. This proves partialRef_le_potential.
Do not apply this relaxation to bestZero at i = 0. The original exact
coefficient suppliers and the proof that a particular potential passes
the checker remain separate.
