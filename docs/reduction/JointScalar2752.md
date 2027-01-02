# Exact scalar criterion for Quoted

Fix k, q, source S, case c, trace u, guard prices g and weights w.
Let R i be rowWeight u (program (16*2^k.val) q (guardRate g) w) i.
Write D x a r for the sum of F.mass t a r over t ∈ members F c u
with nonzero mass and pairOf (offsets k) t a r = x, where F = S.family.
Let A o be ((16*2^k.val-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) times
guardCost (g (finalState u).2.1.val) (finalState u).2.2.1.val o.
For nonnegative g, A is nonnegative by its formula. In Joint.History put

```lean
def ScalarQuote (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ) (w : Weight) : Prop :=
  (∀ i, 0 ≤ rowPrice k q u g w i) ∧
  ∀ initial ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)), ∀ o : Offsets,
    normalized k (pairDraw S.family c u (initial,o)) ≤
      allowance k q u g o * ∏ i, rowPrice k q u g w i

theorem scalar_iff (hg : ∀ f, 0 ≤ g f) :
    ScalarQuote S c u g w ↔
      ∃ (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i)), Nonempty (Quoted S c u g w B)
```

Here pairDraw = D, allowance = A and rowPrice = R. No independence hypothesis
and no change to the initial-set or offset partition is involved.

Given a quote, every R dominates the nonnegative sum of the letter weights.
Partition D by the code vector using sum_fiberwise_of_maps_to. Apply
normalized_cover and TokenSlice.bound to each slice. Pull A out of the
sum over vectors. Fintype.prod_sum turns that sum into a product of letter
sums, each bounded by R. This gives the scalar test.

Conversely use Unit at each date and charge the sole letter R i.
The split draw is exactly D since all codes agree. For any nonnegative cost
the exact lemma is

```lean
theorem token_iff {f : Draw q} {cost : ℚ} (hn : 0 ≤ cost) :
    TokenSlice k f cost ↔ normalized k f ≤ cost
```

The forward direction is TokenSlice.bound. For the reverse take both sites
and roots Fin 0, empty Y and I, denominator 2048, zero coefficients,
one history and one label. All site and root conditions have empty domain,
history uniqueness follows from Unit, and total_empty gives cap one.
Use the entire draw f as that history's draw and common = cost.
Both products in positive are one, so positive is precisely the assumed
normalized inequality. This example shows TokenSlice alone does not imply
any nonempty physical history. No numerical test becomes vacuous. The
scalar bound remains necessary even for a different choice of code or plan.
Apply token_iff at A o times the product of R to finish.
