# Interior pair certificate assembly

Leaf L.3.4.1 uses the weight identities from L.3.1 and the conversion
theorem from L.3.4.0. The implementation base is integration-0101 at
`752b4c1cabb80f68be7993ab50bab8ba8622f7c9`. Neon-1's bridge and
`(2,4)` probe are at `b85406219b97dca9484970883482e38684a72ac4`.
The exact ceiling table and rational scaling are in
[InteriorJointClosure2752 §4.4](InteriorJointClosure2752.md#44-complete-sha-256-verified-75-pair-ceiling-table-cs75-and-final-closure-for-both-lambda--1-and-lambda--257--256).

In the namespace
`Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History`
the target is

```lean
theorem pairBound_all_75 : PairBound fastJointKernel cs75
```

For each `k : Fin 3` and `4 ≤ q ≤ 28`, take `a,b` directly from
the matching `weight_k_q` theorem, whose statement is
`W k q = (a : ℚ) / b`. Each denominator is positive. Write
`D = (16 * 2 ^ k.val)^q * 2^200`. Test the closed natural-number
inequality `a * pairY fastJointKernel k q ≤ cs75 k q * (b * D)`.
The product `b * D` is positive, so this is exactly the corresponding
weighted rational inequality. The bridge `pairBound_of_nat` returns
that inequality for `Dated.kernel (supplyOf jointLedgers)`. Rewriting
with `fastJointKernel_eq` yields the clause for `fastJointKernel`.

To assemble, take arbitrary `k,q` and the two bounds in the definition
of `PairBound`. Split `k` into its three values and `q) into the
twenty-five numerals from 4 through 28. Each branch uses its matching
clause. This gives 75 distinct pairs and no numerical hypotheses on
the final theorem. The sum check for `cs75` is part of L.3.4.0.

The paper's external replay uses a matrix evaluator. Its reported
margins are for that evaluator. The proposed kernel checks here
evaluate the Lean `fastJointKernel` and are the acceptance condition
for the 75 concrete inequalities. The archived `l34probe` queue
entry is still incoming at handoff. Use its actual time and RSS,
or the successor VM probe, to select evaluation shards.
