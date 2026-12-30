# Slicing the shared edge check by shape and role

In Uniform2754.ChainDetailed.Product.CellCommon define

```lean
private def edgeSlice (s : Fin 5) (r : Fin 3) : Prop :=
  ∀ (k : Fin 9) (m : Fin 5),
    ((sharedEBank.get (((s.val*3+r.val)*9+k.val)*5+m.val)).all fun e =>
      decide (e.a+e.b ≤ k.val+m.val) && e.shifts.all fun p => decide (p.1 < 20)) = true
```

The theorem shared_edge_bounds : EdgeBounds sharedEBank is definitionally
the universal closure of this predicate over s and r. For each of the
fifteen pairs prove edgeSlice s r by a separate kernel decision.
Introduce s and r and eliminate both finite indices in increasing order,
applying the corresponding closed proof with no reduction of the bank.

For each pair the addresses form the interval starting at 45·(3s+r)
of length 45. Thus the disjoint slices cover all 675 addresses including
empty groups. Both bounds on every edge and all shifts remain unchanged.
Disable asynchronous elaboration in this module to keep the individual
decisions sequential. The largest single decision visits 45 groups.
The edge counts may be uneven and total checking time can increase.
