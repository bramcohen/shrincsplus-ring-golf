# Pay a pooled Interior fibre with local integer inequalities

Use History, with the opens of InteriorSeparate at 9c25b7459.
The ticket branch lacks the trial HM1Balance module. We can remove
that dependency by accepting the intermediate vectors of any one
prefix evaluation. In particular no table of intermediate values
needs to be stored when they are computed by a function.

```lean
theorem prefix_sum {ι : Type} (s : Finset ι) (sz : ℕ → ℕ) (depth d : ℕ)
    (hd : 0 < d) (M : ∀ b, Fin (sz b) → Fin (sz (b+1)) → ℕ)
    (X : ι → ∀ b, Fin (sz b) → ℚ)
    (A : ι → ∀ b, Fin (sz b) → ℕ)
    (V : ∀ b, Fin (sz b) → ℕ)
    (top : ∀ c ∈ s, ∀ i, X c depth i ≤ A c depth i)
    (step : ∀ c ∈ s, ∀ b < depth, ∀ i, (d : ℚ) * X c b i ≤
      (d : ℚ) * A c b i + ∑ j, (M b i j : ℚ) * X c (b+1) j)
    (last : ∀ i, ∑ c ∈ s, A c depth i ≤ V depth i)
    (row : ∀ b < depth, ∀ i,
      d * (∑ c ∈ s, A c b i) + ∑ j, M b i j * V (b+1) j ≤ d * V b i) :
    ∀ i, ∑ c ∈ s, X c 0 i ≤ (V 0 i : ℚ)
```

Induct backwards on b from depth to zero using Nat.decreasingInduction
or induction on depth−b. At the top sum top and cast last. For the
step multiply the desired inequality by positive d. Distribute across
the sum and apply step termwise. Split the sum of additions, commute
the case and j sums in the second term and factor out M b i j.
Apply the induction hypothesis for j under its nonnegative coefficient.
Reassemble the first term by mul_sum backwards and cast row.
No sign condition on X is needed. The inequality row is automatic for
V b i equal to the sum of A plus the ceiling of the dot product over
d by the division algorithm. Using a common M requires the prefix
linearity condition of InteriorFlag2752. Its proof is separate.

```lean
theorem prefix_members (k : Fin 3) (q : ℕ) (S : Source k q)
    (s : Finset Case) (m : ℕ) (init V : Fin m → ℕ)
    (X : Case → Fin m → ℚ) (n : ℕ)
    (pay : ∀ c ∈ s,
      avg (fun a => avg (S.family.toPaths.sched selected c a)) ≤
        handoff * ((∑ i, (init i : ℚ) * X c i) / denom k q))
    (bound : ∀ i, ∑ c ∈ s, X c i ≤ (V i : ℚ))
    (cap : ∑ i, init i * V i ≤ n) :
    (∑ c ∈ s, ∑ x ∈ S.family.toPaths.members selected c,
      avg (fun a => avg (S.family.toPaths.mass x a))) ≤
      handoff * ((n : ℚ) / denom k q)
```

Rewrite the member sums by PathsAt.average and sum pay. Factor out
handoff and the common denominator. Swap the two sums, factor out
each initial weight and use bound by nonnegativity of that weight.
The resulting dot product is bounded by the cast of cap. Both the
handoff and denominator are positive. Supply bound from prefix_sum
with X at zero. Use the grant for n in proposal_tickets. The physical
suffix enters through pay and the values A at first dates. Entries
in X and A beyond a case's first date can be zero. Giving a case
its own rounded prefix instead need not satisfy step.
