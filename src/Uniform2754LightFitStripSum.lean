import Uniform2754LightCost

/-! UNTESTED. A strip total bounded by summed ceilings: if each term of a family is at most its ceiling for `k <= q` and the ceilings sum
to at most `bound`, then the family sums to at most `bound`. By induction with the `sumTo` recurrence. -/
namespace Uniform2754.LightCost

/-- UNTESTED. Termwise comparison below `n` gives the comparison of the sums. -/
theorem sumTo_le_sumTo (f g : Nat → Nat) (n : Nat) (h : ∀ k, k < n → f k ≤ g k) : sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ]
    exact Nat.add_le_add (ih fun k hk => h k (by omega)) (h n (by omega))

/-- UNTESTED. `sumTo s (q+1) <= bound` from `s k <= ceiling k` for `k <= q` and `sumTo ceiling (q+1) <= bound`. -/
theorem sumTo_le_of_ceiling (s ceiling : Nat → Nat) (q bound : Nat) (hk : ∀ k, k ≤ q → s k ≤ ceiling k)
    (hsum : sumTo ceiling (q+1) ≤ bound) : sumTo s (q+1) ≤ bound :=
  Nat.le_trans (sumTo_le_sumTo s ceiling (q+1) fun k hk' => hk k (by omega)) hsum

#print axioms sumTo_le_sumTo
#print axioms sumTo_le_of_ceiling
end Uniform2754.LightCost
