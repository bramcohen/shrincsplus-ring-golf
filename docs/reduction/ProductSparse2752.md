# Comparing the least receipt on reachable rows

Let D j s select the keys in the proposed integer page at j. It may
omit supported states. Use the rounded offers and guard from ProductLeast.
For a general offer list, reuse Safe and local_le from ProductStop.

```lean
theorem sparse_le (B : Offers) (g : Mix.State → Nat → ℚ) (D : Sparse) (V : Page)
    (pos : ∀ j ≤ 11, ∀ s, D j s → ∀ r ≤ 48, 0 ≤ V j s r)
    (anti : ∀ j ≤ 11, ∀ s, D j s → ∀ r < 48, V j s (r+1) ≤ V j s r)
    (safe : ∀ j < 11, ∀ s, D j s → Safe D j ⟨B.payment j s,B.items j s⟩)
    (step : ∀ j < 11, ∀ s, D j s → ∀ r ≤ 48,
      StepHolds V j s r (B.payment j s) (B.items j s))
    (last : ∀ s, D 11 s → ∀ r ≤ 48, g s r ≤ V 11 s r)
    (j : Nat) (hj : j ≤ 11) (s : Mix.State) (hs : D j s)
    (r : Nat) (hr : r ≤ 48) : page B g j s r ≤ V j s r

theorem diagonal {k : Fin 3} {i : Fin 28} (A : Reentry.CellDataC k i) :
    A.diagRoot ≤ min (A.meanRoot / 2) A.feeRoot
```

Induct down from eleven. Apply hull_le at the terminal using last.
Otherwise unroll page by page_step. For each lane local_le transfers
the next-row inequality on exactly the reads in Safe. Apply step and
divide by 2^68, then hull_le using only the current selected row.
Unlike comparison via an infinite extension, no default value on missing
rows is required. For diagonal use the first branch of qCell and the
d = 0 member of its second branch, whose denominator is one.

For the numerical replay, zero out unvisited rows when a total page is
required. These rows are also antitone. The stored guard is rounded up.
Every item still points into the next frontier. The implementation
contracts rank shifts before mixing in the quota shift. The resulting
read is at cl (cl r v) h, at most cl r (h+v) by ProductFold.early.
Thus the antitone page makes this an upper bound even when a positive
quota shift clips at the largest lane. The final directed ceiling keeps
the upper bound. With nonnegative terms bounded lane by lane by lane
zero, a 256-bit bound on lane zero including rounding suffices to exclude
inter-lane carry. Check decreasing order after each update by subtracting
the vector of lanes 1 through 48 from the vector of lanes 0 through 47
with 2^255 added to each minuend. Each stored lane is below 2^188, so
no borrow crosses a digit, and all sentinels survive exactly for a
decreasing row.
