# Scaled Interior groups on the ticket source

Work over InteriorParamJoint at 5efba78c4 in the namespace of
History.unroundedPair. The SourceCheck bound uses handoff = 257/256.
It cannot supply the unscaled paid premise of pair_pooled from an
upper bound alone. At numerator and denominator one the upper bound
permits 257/256, strictly greater than one. The unscaled theorem is
valid but would require a sharper certificate.

```lean
theorem grouped_pair {ι : Type} [DecidableEq ι]
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val+1)
    (S : Source k (i.val+1))
    (key : Bool × ℕ × ℕ → ι) (cost : ι → ℕ)
    (paid : ∀ g ∈ (cases selected k (i.val+1)).image key,
      (∑ c ∈ (cases selected k (i.val+1)).filter (fun c => key c = g),
        avg (fun a => avg (S.family.toPaths.sched selected c a))) ≤
        handoff * ((cost g : ℚ) / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200))) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤
      handoff * (W k (i.val+1) *
        ((∑ g ∈ (cases selected k (i.val+1)).image key, (cost g : ℚ)) /
          ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200)))
```

Use the first half of unroundedPair, including S.covers and path
nonnegativity. Partition the sum over cases by key. Each case belongs
to its own image fibre and to no other. Sum paid over these fibres.
Pull out the common factor and denominator. Multiply by nonnegative W
and commute with handoff. Specialize cost to Pool.cost only at the
caller, allowing this proof on the Param base without importing Pool.
Key can be (endpoint, previous). The case partition contributes no slack.

For the aggregate use one ceiling per pair before multiplying the
sum by handoff. If the unscaled sum is at most 2,220,522,489, its
scaled ceiling is 2,229,196,405 since the division by 256 gives
2,229,196,404 remainder 249. Adding 3,752,528 gives 2,232,948,933,
below 2,239,234,048 by 6,285,115 ticks. Do not round the factor
inside each group. This checks affordability only. A proof that the
concrete costs pay each grouped physical average is still required.
