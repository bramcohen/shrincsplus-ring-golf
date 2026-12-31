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

## Reached rows in the forty cells

Run scripts/ProductSweep2752.py with no arguments or the two serialized
CandidateProductRows outputs (scalar, edge). The optional inputs have
pinned hashes and are reserialized before use. The script checks all
49 lanes for every selected row, including the terminal row, and the
supported-state restrictions at all twelve times. The distinct row
counts in order are 317, 6117, 24310, 67070, seven copies of 42207,
then 67736. Total 460,999. The 317 packed detailed roots hash to
`0f6dd5420f660b053c35bd7e82f6e02444d4a231f8493f42ee2660807e59bba5`.
The full 43-line stdout has SHA-256
`420b38ea5d0c3a024000b986016622fbb3f83bb3393c3f7ae72024c3e1ef1161`.
The weighted fee 9445.010844633 and mean 27802.602123923 μG are
unchanged. These are Python checks in 256-bit lanes. The Lean checker
uses 144-bit lanes and needs its own overflow checks.

The four added modules through 9ba1bc8f0 take 10,132 raw B above the
scenario in ProductStatus. Conditional Product is now 2,085,282 B,
leaving 75,592 B combined with the 845,345 raw B in RetainedSupply.
The frontier certificates and build feasibility remain outstanding.
