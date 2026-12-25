import RetryAllowance2752

/-! Section 3.3. Multiply the four strict offer allowances on issued
draws by conditioning on the blocks charged so far. This needs bounds
within each such group, not independence of the four searches. -/

namespace Alias29.SignRetry.PaidLoop.Allowance
open ShrincsGolf Alias29.Contest Finset
open Uniform2752.Bridge (strict)
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {S A : Type} [Fintype A]

def OnIssued (d : A → Decision S) (prior more : A → Nat) (q : ℝ) : Prop :=
  ∀ n, (𝔼 a, if prior a = n then (issued (d a) : ℝ) * blockRate BUDGET_SIGN ^ more a else 0) ≤
    (𝔼 a, if prior a = n then (issued (d a) : ℝ) else 0) * q

private theorem group (prior : A → Nat) (f : A → ℝ) :
    (𝔼 a, f a * blockRate BUDGET_SIGN ^ prior a) =
      ∑ n ∈ univ.image prior, (𝔼 a, if prior a = n then f a else 0) * blockRate BUDGET_SIGN ^ n := by
  simp_rw [expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro a ha
  simp [ite_mul, mem_image_of_mem prior ha]

theorem OnIssued.add {d : A → Decision S} {prior more : A → Nat} {q v : ℝ}
    (step : OnIssued d prior more q) (nonneg : 0 ≤ q) (base : Quote d prior issued v) :
    Quote d (fun a => prior a + more a) issued (v * q) := by
  rw [Quote, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right base nonneg)
  simp_rw [show ∀ a, (issued (d a) : ℝ) * blockRate BUDGET_SIGN ^ (prior a + more a) =
      (issued (d a) : ℝ) * blockRate BUDGET_SIGN ^ more a * blockRate BUDGET_SIGN ^ prior a by
    intro a; rw [add_comm, pow_add, mul_assoc]]
  rw [group prior, group prior, sum_mul]
  apply sum_le_sum
  intro n _
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (step n) (pow_nonneg (zero_le_one.trans (blockRate_one _)) _)

/-- Allocate all non-offer work to `base`, then account for each scan
on the same issued draws. This is an accounting order. -/
def cumulative (base : A → Nat) (offers : Nat → A → Nat) : Nat → A → Nat
  | 0 => base
  | i+1 => fun a => cumulative base offers i a + offers i a

def multiplier (i : Nat) := (strict.SR i : ℝ) / 10^10

/-- One way to supply the issue price in `strict_iff`. Each stage
needs the SR bound on issued draws at fixed cumulative cost. -/
theorem issue_price {d : A → Decision S} {base : A → Nat} {offers : Nat → A → Nat} {n : Nat}
    (first : Quote d base issued (blockRate BUDGET_SIGN ^ n))
    (each : ∀ i < 4, OnIssued d (cumulative base offers i) (offers i) (multiplier i)) :
    Quote d (cumulative base offers 4) issued
      ((strictOffers : ℝ) * blockRate BUDGET_SIGN ^ n) := by
  have pos (i : Nat) : 0 ≤ multiplier i := by unfold multiplier; positivity
  have h := (each 3 (by decide)).add (pos _) ((each 2 (by decide)).add (pos _)
    ((each 1 (by decide)).add (pos _) ((each 0 (by decide)).add (pos _) first)))
  rw [show (strictOffers : ℝ) * blockRate BUDGET_SIGN ^ n =
      blockRate BUDGET_SIGN ^ n * multiplier 0 * multiplier 1 * multiplier 2 * multiplier 3 by
    unfold strictOffers multiplier; dsimp only; push_cast; ring]
  exact h

#print axioms OnIssued.add
#print axioms issue_price
end
end Alias29.SignRetry.PaidLoop.Allowance
