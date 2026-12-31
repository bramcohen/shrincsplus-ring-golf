# Average over terminal columns after owner separation

Work in Joint.History. For a fixed record label the n centers and h
ordered guard helpers by the disjoint sum I = Fin n ⊕ Fin h. Write
f : I → Fin q for their injection into the bucket, and v : I → Column
for the prescribed helper columns. The target column is t. Put

```lean
def pin (v x : Column) : ℚ := if x = v then 1 else 0
def guardPins (k : Fin 3) (f : I → Fin q) (v : I → Column) (t : Column)
    (R : Core k → ℚ) (z : Law.Columns k q) :=
  (∏ i, pin (v i) (z.1 (f i)).1) * (R z.2.1 * pin t z.2.2.1)
theorem guardMean (k : Fin 3) (f : I → Fin q) (inj : Function.Injective f)
    (v : I → Column) (t : Column) (R : Core k → ℚ) :
    avg (guardPins k f v t R) = avg R / 1020^(1+Fintype.card I)
```

Each fixed column has weight 1/1020 using PhysicalRanks.cardColumn.
Averaging over Column × Other ignores the unused Other. Project the
helper product through Law.avg_restrict with f and multiply its means
via avg_factors. On the target split off its core by avg_rectangle and
repeat the same one-column calculation. Apply avg_rectangle again to
combine the two independent sides. For the displayed I this gives the
factor 1020^(-(1+n+h)) in columnPrice. The remaining core price R is
arbitrary. In particular it can contain the target-dependent route
tests. Apply Law.owner_product with K = guardPins to combine with owner
prices for all helpers.

This calculation uses the columns in Law.splitOwners, which come after
the 45-turn tape split. To identify pins with visible columns require
used (f i) = false for every selected label. Then visible leaves their
entire column unchanged by definition. This condition is necessary for
that identity in general. With used true a column whose first bit is
true is replaced by one starting with false. No independence from
conditioning on a trace or on a random choice of f is asserted.
