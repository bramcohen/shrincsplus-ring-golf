# Early gaps and the shared invoice

The goal is the gap argument of `Joint.applied` in `JointPlan.lean`.
Use the names in `OrbitLimits.Suffix.AnyCut.Forest`, with `Direct` and
`Paired.Forest` open. File names below omit the prefix `Uniform2754ChainRepair`
in `trade2755`. Check which dependencies have reached public `src/`.

```lean
∀ (k : Fin 3) (n : ℕ), 29 ≤ n → n ≤ 73 → Active k n →
  sharedInvoice k n (RepairTotal.Shared.plan k n)
```

`GapPoolLedger.lean` accepts either `lengthLine` or `pooledLine` at each
date. The sibling-root bound `core_of_shared` does not supply the window
menus or the prefix estimates. This route needs no `SharedTarget` premise.

## G — Window geometry, rates and menu certificates

For each active pair above, supply the following data and proofs to P.

* At zero give `y : Fin 63 → ℚ`, zero on omitted lengths. For each
  `i ∈ kept n 0`, provide a `w : WindowPlan 0 i`, `hw : w.depth ≤ 11`
  and `Menu n k (by decide : 0 < 26) w hw 1 (rootM k n) (y i)`.
  This closes the first branch of `RowPaid` in `GapLoadCells.lean`.
* For each `0 < j < 26`, write `j = 4*b.val+c` with `b : Fin 11` and
  `c < 4`. Supply concrete `m` and `W : Weights m` with proofs of
  `W.Sound n k j` and `W.Channels n k hj (b.val+1)`, where `hj : j < 26`.
  Use the same executable W for both pieces. Sound checks nonnegativity
  and the forecast envelope on every valid tier and degree through n.
  Channels needs a window of depth at most 11 for every kept index,
  with either a `VectorTicket` for its coefficients or a `RoutedTicket`
  for one tilt and tail price.

Start with `GapPoolWeights.lean`, `GapPoolPricing.lean`,
`VectorTicket.apply` in `GapPoolVector.lean`, `RoutedTicket.scale` in
`GapPoolRoute.lean` and `Walk.routed` in `GapPoolGrid.lean`.
Use `Fold.md`, `Integer.py`, `Packed.md` and `PackedDelivered.lean` to
trace the rates, packed inputs and endpoint products to the geometry.

### Kept indices and long windows

Generate menus by testing every index against `kept n j`. Length is
`i.val+1`. A cutoff at the largest retained length can include holes.
For example, the preliminary enumeration for n = 29 at both j = 0
and j = 1 retains lengths 1 through 31 and 33 through 34, omitting 32.
Check the membership tests in Lean before using this enumeration.

For each retained length from 58 through 63, G must supply a separate
menu. At zero, P sums the corresponding y values. On later dates,
`Weights.gather` sums `W.tail i t` over all kept indices for each
tilt t. A common tilt can share the calculation of the fee. The total
still includes every retained coefficient.

`FoldPrice.py` puts a single occupancy charge starting at length 58
in forecast slot 64. That slot has no corresponding `Fin 63` index.
First compare the sum of the individual menu prices with the available
budget. To use a single charge directly for the union of long events,
one would need to prove that it covers their summed occurrence costs
and provide an alternative to the per-index step in `sharedInvoice.paid`.

## P — Exact prefix and row budgets

At zero, build `lengthLine k n 0 (V 0)` with G's y and the omitted
case. Bound `commonPrice k n * (Load.unitCap k * ∑ i, y i)` by `V 0`.
For each later j supply a cutoff, `Q : ℕ → Paired.Scalar` and
`D : ℕ → ℚ`. Prove both remaining inequalities for `Weights.install`.

```lean
Single.Estimate n (Event.width k) cut b c
  (fun g r => if Tier.ok n (grouping n c g r)
    then W.pooled n k j (grouping n c g r) else 0) Q D

commonPrice k n * (Load.unitCap k *
  Paired.starting (Event.width k) n false (Q 0)) ≤ V j
```

Apply `Weights.install` to get `pooledLine k n j (V j)`. Supply
`V : ℕ → ℚ` and prove the sum in `sharedInvoice` over `Fin 44`, with
terms zeroed for dates ≥ 26, is at most `(RepairTotal.Shared.plan k n : ℚ) / 2^20`.
Start with `GapClipEstimate.lean`, `GapPoolCells.lean`, `GapPoolPricing.lean`,
`FoldPrice.py`, `FoldRows.csv`, `MixBudget.py` and `FoldPlan.lean`.
Justify rounding and all omitted mass in Lean. The forecast alone
does not check `Single.Estimate`.

## First joint milestone

Use `(k,n) = (0,29)`. Close every retained length at j = 0 and
one entire pooled line at j = 1 (b = 0, c = 1). Then complete all
26 dates against **51,763,847 ticks** before expanding to 129 rows.

Compare budgets row by row. `GapClipPlan` exceeds `FoldPlan` on 63 of
129 rows despite a lower total. The scheduled integers in `GapRoundPlan`,
`GapClusterPlan` and `GapTrimPlan` each fit every row. Any alternative
still needs a certified invoice. Recheck the caps after compact rounding.
