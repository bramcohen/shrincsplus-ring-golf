# From pooled schedules to the joint Interior cap

In InteriorFold with Uniform2752InteriorPoolPair at d51907261 and
Uniform2752InteriorFoldHelpers, keep the cover, spill and payment
arguments at the actual pair. A common group type suffices, for
example take pairs of naturals and select the finite set used by
the plan at the current width and load.

```lean
theorem joint_of_pools {ι : Type}
    (groups : Fin 3 → ℕ → Finset ι)
    (sched : Fin 3 → (q : ℕ) → ι → Bucket q → Ticket → ℚ)
    (p : Fin 3 → ℕ → ι → Pool) (ticks : Fin 3 → ℕ → ℚ)
    (pos : ∀ k q, ∀ g ∈ groups k q, ∀ a r, 0 ≤ sched k q g a r)
    (dom : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val+1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
      1 ≤ ∑ g ∈ groups k (i.val+1), sched k (i.val+1) g a r)
    (paid : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val+1 →
      ∀ g ∈ groups k (i.val+1),
      avg (fun a : Bucket (i.val+1) => avg (sched k (i.val+1) g a)) ≤
      ((p k (i.val+1) g).cost : ℚ) / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200))
    (cap : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val+1 →
      W k (i.val+1) * ((∑ g ∈ groups k (i.val+1), (p k (i.val+1) g).cost : ℕ) : ℚ) /
        ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200) ≤ ticks k (i.val+1))
    (total : ∑ k : Fin 3, ∑ i : Fin 28,
      (if 4 ≤ i.val+1 then ticks k (i.val+1) else 0) ≤ 2235481520) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2
```

Apply joint_fold to Helpers.A, the four helper sets, their four
marginals and cover, the cast of spillTicks and the given ticks.
Apply spill_ceil to the spill part. For the pair argument apply
pair_pooled at this group set with pos, dom, paid and cap.
Distribute the if over addition and split the finite sums by
sum_add_distrib twice. Cast spill_ceil_sum and add total.
The addition is 3,752,528 + 2,235,481,520 = 2,239,234,048.
This route has no per-case caseX or xOf requirement.
