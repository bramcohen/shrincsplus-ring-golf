# RS-27. Radius panel guards

Keep Late22 and LateWeightedShare untouched. In RadiusMini.Mixed put

```lean
abbrev panelCheck (s p D : Nat) (xs : List Nat) :=
  ∀ y : Fin (p+1), ∀ γ : Fin (9-p-D),
    fusedValid s p D y.val γ.val xs[y.val*(9-p-D)+γ.val]!
```

For the 420 closed panels p ≤ 6 and 2 ≤ D ≤ 8−p. The literal widths
in the current declarations are exactly p+1 and 9−p−D and the
linearization stride is the latter. This is a check on each closed
instance. No cancellation of truncated subtraction for arbitrary
arguments is needed. After unfolding panelCheck and fusedValid the
same decide +kernel proof checks each block. Keep all panel declarations
and applications so the consumers see definitionally equal results.

For frontWords reuse the proposal computation in
Uniform2754ChainRadiusProofJointFrontAll22, also used at ddc0c08df.
Evaluate (List.range 23).map frontWord with the standard eval% term.
Treat the resulting list as untrusted. For each n < 23 firstGuard n
still requires the Pilot22.pay bound at 1 and exact equality of the
entry with Pilot22.pay at 2^(64*n+32). Keep all 23 kernel checks and
firstOK. The generator has no role in the soundness of those checks.
This saves source literals and adds generation time at elaboration.
It changes no μG bound.
