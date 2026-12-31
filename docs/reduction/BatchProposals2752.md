# Keep all eleven histogram checks

Use Uniform2752FinalPGuardHistReplay at 07cc29e1e in
Short2755.Primary.RootGame.Alias29.FastPairs. Import Mathlib.Tactic.Eval.
For each start s in 0,16,…,160, put n = min 16 (165 − s).
The first and last declarations and the public result are

```lean
def histBatchVal0 : Nat := eval% (histPairBlock 0 16)
def histBatchVal160 : Nat := eval% (histPairBlock 160 5)
private theorem histBatch0 : histPairBlock 0 16 = histBatchVal0
private theorem histBatch160 : histPairBlock 160 5 = histBatchVal160
theorem histPair_eq : histPairBlock 0 165 = histPairPack
```

All eleven right sides are proposals. Keep each closed batch equality
by kernel decision. Keep the literal histPairPack, its independent sum
check histBatchSum_eq, all three count definitions and hist10_eq.

For any i,n, the block at zero of length i+n is the sum of the block at
i of length n and the block at zero of length i. At n = 0 the first
summand vanishes. At the successor, unfold the last row at i+n,
apply induction and reassociate the two additions. This is exactly
splitHistPairBlock specialized to zero. Starting at 165, remove the
last five rows, then nine groups of sixteen. Substitute the eleven
checked equalities including the initial sixteen rows. The resulting
right-associated sum in descending start order is the checked literal.
Hence any accepted proposals yield the same packed natural and the
same projections, with no assumption about the evaluator or the
absence of inter-limb carries. The kernel batch sizes are unchanged.
The added evaluation cost and the Mathlib import require queue review.
