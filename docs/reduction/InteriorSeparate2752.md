# Interior fallback with independent case checks

Use History at 13f413ef6, with the opens of InteriorQuotas. For
independent evaluations the existential kernel belongs inside the
pair. Only its values on the cases of that pair enter the bill.

```lean
theorem separate_tickets
    (data : ∀ (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val+1),
      ∃ (rate : ℕ) (f : Kernel),
        let q := i.val+1
        let S := fromTickets k q lo i.isLt (menuAt q rate)
        (∀ c ∈ cases selected k q, Nonempty (SourceCheck S c f)) ∧
        pairY f k q ≤ quota k q) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2
```

Follow grouped_tickets with cs75 and total75.le. In the local
obligation take rate, f, cert, cap from data. Use unroundedPair on
the indicated S and cert. Its right side is handoff times exactPair.
By quota_iff applied to pairY, using the right disjunct cap, exactPair
is at most cs75 definitionally after unfolding denom and exactPair.
Multiply by nonnegative handoff and compose. The spill and final
linear inequality are unchanged. This route needs no grant table.

For mixed use, any single fibre in proposal_tickets can instead be
discharged independently, leaving other fibres pooled.

```lean
theorem separate_members (k : Fin 3) (q : ℕ) (S : Source k q)
    (s : Finset (Bool × ℕ × ℕ)) (f : Kernel) (n : ℕ)
    (cert : ∀ c ∈ s, Nonempty (SourceCheck S c f))
    (cap : (∑ c ∈ s, f k q c (previous k q c)) ≤ n) :
    (∑ c ∈ s, ∑ x ∈ S.family.toPaths.members selected c,
      avg (fun a => avg (S.family.toPaths.mass x a))) ≤
      handoff * ((n : ℚ) / denom k q)
```

First take n equal to the sum. Expand Nat.cast_sum, Finset.sum_div
and Finset.mul_sum. Apply sum_le_sum and rewrite the inner member
sum backwards by S.family.toPaths.average selected c. Take a check
from cert and use its bound, unfolding kernelCost and denom. For
larger n apply monotonicity using cap cast to rationals, positivity
of denom and nonnegativity of handoff. Specialize s to the filtered
cases and n to the decoded grant for that key. The same S must serve
every fibre of the pair. In particular different choices of the
ticket rate on different fibres cannot be combined by this lemma.

Neither argument obtains SourceCheck from an integer. The eval field
requires a successful roundedValue and the remaining fields still
require the physical inequalities and coverage.
