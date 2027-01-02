# Exact column substitution without independence assumptions on the trace

Fix a roster f : I ↪ Fin q. Let X = Bucket q × Ticket and
Y = (I → Column) × Column. For x : X read the selected helpers' actual
columns in roster order and the target column into read x : Y.
Write put x y by replacing exactly those columns by y through the
ticket equivalence Reentry.draw. This retains every owner, early bit,
ordinary vector and unused rank. At helper label j use the unique
preimage of j if it exists. Otherwise keep the helper unchanged.

For every x,y,z, direct projection and injectivity give

    read (put x y) = y
    put (put x y) z = put x z
    put x (read x) = x.

Consequently (x,y) ↦ (put x y, read x) is an involution, so it preserves
the uniform average over X × Y. Suppose F x ≠ 0 implies read x = t.
Average F x with the extra unused y, apply the involution, and average
first over y. By read-after-put the only possibly nonzero term in the
inner sum is at t. This proves the exact identity

```lean
theorem pinAvg (k : Fin 3) (f : I ↪ Fin q) (t : (I → Column) × Column)
    (F : Bucket q × Ticket → ℚ)
    (pins : ∀ x, F x ≠ 0 → readCols k f x = t) :
    avg F = avg (fun x => F (putCols k f x t)) / 1020^(1+Fintype.card I)
```

since Fintype.card Y = 1020^(1+card I). Apply this with the indicator
already implicit in fixedDraw. The condition is exactly fixedPins.
Using avg_prod and commuting the constant normalization gives

```lean
normalized k (fixedDraw S c u z t f) =
  normalized k (forcedDraw S c u z t f) /
    1020^(1+(finalState u).2.2.1.val+z.2.1.val)
```

where forcedDraw substitutes (Sum.elim t.2.1 t.2.2,t.1). The assigned
first column bit is also used in the resampled turn-44 predicates.
It must not be resampled or charged a second time. Even a test solely
of that bit satisfies the identity. Subsequent tape bounds must use
the substituted bit literally. No disjointness from a set of tape reads
is required for this substitution.
