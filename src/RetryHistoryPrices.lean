import RetryAllowance2752

/-! Section 3.3. Give later visits a larger continuation value. The
initial value stays at the keygen-plus-one allowance. A skip leaves
the value unchanged. Only the first retry has to pay for the increase.
The two sets of rates and all three conditional prices are hypotheses
on a single draw, which may include an outside-table refresh. -/
namespace Alias29.SignRetry.PaidLoop.Allowance
open ShrincsGolf Alias29.Contest
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {i r v f c g : ℝ}

/-- Transfer a factor in the retry price into the next continuation. -/
private theorem carry (h : Fits i (r * g) v f c) :
    Fits i r v f c (v * g) := by
  refine ⟨h.stop, h.skip, ?_, ?_⟩
  · rw [← mul_assoc, mul_right_comm r v]
    exact h.again
  · convert h.step using 1
    ring

/-- Multiplying the continuation and issue prices by a common factor
preserves the constant test. -/
private theorem scale (h : Fits i r v f c) (hg : 1 ≤ g) :
    Fits (i * g) r (v * g) f c := by
  have gn := zero_le_one.trans hg
  refine ⟨one_le_mul_of_one_le_of_one_le h.stop hg, ?_, ?_, ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.skip gn
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.again gn
  · simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right h.step gn

/-- The original value at the initial slot count. No setup adjustment
is needed to use `initial_of_keygen` or `initial_of_tree`. -/
def historyValue (slots k : Nat) : ℝ :=
  if k = slots then value2752 else value2752 * blockRate BUDGET_SIGN ^ 7060

@[simp] theorem history_start (slots : Nat) : historyValue slots slots = value2752 := if_pos rfl

theorem history_stop (slots k : Nat) : 1 ≤ historyValue slots k := by
  have z := blockRate_one BUDGET_SIGN
  have v : 1 ≤ value2752 := one_le_pow₀ z
  unfold historyValue
  split
  · exact v
  · exact one_le_mul_of_one_le_of_one_le v (one_le_pow₀ z)

def nonSkip (slots k : Nat) : ℝ :=
  if k = slots then 13204647/10^12 else 123456/10^10

def retryCap (slots k : Nat) : ℝ :=
  if k = slots then 24106/10^15 else 25814/10^15

theorem history_fit {slots k : Nat} (hk : k < slots) :
    Fits ((strictOffers : ℝ) * blockRate BUDGET_SIGN ^ 3021005)
      (blockRate BUDGET_SIGN ^ 2500000) (historyValue slots (k+1))
      (nonSkip slots (k+1)) (retryCap slots (k+1)) (historyValue slots k) := by
  have next : historyValue slots k = value2752 * blockRate BUDGET_SIGN ^ 7060 :=
    if_neg hk.ne
  rw [next]
  by_cases e : k+1 = slots
  · rw [e, history_start, nonSkip, retryCap, if_pos rfl, if_pos rfl]
    apply carry
    rw [← pow_add]
    exact (first_iff _).mpr le_rfl
  · have old : historyValue slots (k+1) = value2752 * blockRate BUDGET_SIGN ^ 7060 :=
      if_neg e
    rw [old, nonSkip, retryCap, if_neg e, if_neg e]
    have lower := (later_iff 3013945).mpr (by decide)
    have h := scale lower (one_le_pow₀ (blockRate_one BUDGET_SIGN) (n := 7060))
    rw [mul_assoc, ← pow_add] at h
    exact h

/-- Use at any non-exhausted slot count, with the rates at that
history. The count here is the one *before* paying for this visit. -/
theorem history_step {S A : Type} [Fintype A] [Nonempty A] {p : PaidLoop S A}
    {n k slots : Nat} {s : S} (hk : k < slots)
    (cost : p.Prices n k s ((strictOffers : ℝ) * blockRate BUDGET_SIGN ^ 3021005)
      (blockRate BUDGET_SIGN ^ 2500000))
    (skip : (𝔼 a, (skipped (p.visit n k s a) : ℝ)) ≤ 1 - nonSkip slots (k+1))
    (retry : (𝔼 a, (retried (p.visit n k s a) : ℝ)) ≤ retryCap slots (k+1)) :
    p.stepPrice (fun _ j _ => historyValue slots j) n k s ≤ historyValue slots (k+1) :=
  cost.step_slots _ (zero_le_one.trans (history_stop _ _)) skip retry (history_fit hk)

#print axioms history_start
#print axioms history_stop
#print axioms history_fit
#print axioms history_step
end
end Alias29.SignRetry.PaidLoop.Allowance
