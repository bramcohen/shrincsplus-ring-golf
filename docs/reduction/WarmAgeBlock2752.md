# Substitution inside the actual Warm transition

At 81ec805f8 in Adjusted.Tight.Forward use the recurrence in
[WarmAge](WarmAge2752.md) as follows. For a cutoff k and arbitrary
F vanishing on n ≥ k, define the two families below. Use the same
free rate r as planned. Here we convert a free factor directly to a
marked one, which saves an intermediate conversion.

```lean
def unmarkedRows (r : ℚ) (k : ℕ) (F : ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0, C => lift C r F
  | D+1, C => fun i => substitute r 2 (unmarkedRows r k F D (C+1)) (k-i) i

def ageRows (r : ℚ) (k : ℕ) (F : ℕ → ℚ) : ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, D, C => unmarkedRows r k F D C
  | M+1, D, C => fun i => substitute r 4 (ageRows r k F M D (C+1)) (k-i) i

theorem ageRows_eq (r : ℚ) (k : ℕ) (F : ℕ → ℚ)
    (cut : ∀ n, k ≤ n → F n = 0) (M D C : ℕ) :
    ageRows r k F M D C = lift M 4 (lift D 2 (lift C r F))
```

First induct on D generalizing C, applying age_free_step to prove the
unmarked identity. Then induct on M generalizing C. For the successor
take G = lift M 4 (lift D 2 (lift C r F)). Three applications of
lift_cut prove its cutoff. Commute the free factor of lift 1 r G
through the two outer lifts and merge it with lift C r. Merge the
new marked factor of lift 1 4 G with lift M 4. Apply substitute_eq.

For the fine kernel let s be the input and g the rank functional
at a single Slot, namely rank k q A K p (fun f => f slot) V. Set

    F(i,h,n) = if n < k then g (.inl (compress s n i h)) else 0.

Compute the new block on .inl s by dualScan s.base.two s.two
applied to the function sending i,h to

    ageRows (current u (index p)) k (F i h)
      s.three (s.base.three-s.three) (q-s.base.size) i.

On .inr l return g (.inr l). For equality to warmBlock unfold the
push. The loose case is definitional. For the fine case the explicit
test n < k gives the required cutoff for every i,h. Replace ageRows
by ageRows_eq. Rewrite age_scan backwards and expand dualScan, using
(D+M)−M=D. The result is planned, even when s.three > s.base.three,
because both definitions then use truncated subtraction. Thus the
kernel equality holds on all rows, without a reachable-state premise.
Substitution into warm_invoice preserves the exact bill at 0 μG cost.
The function definitions specify entries. Evaluate them with shared
descending arrays to realize the linear per-conversion work.
