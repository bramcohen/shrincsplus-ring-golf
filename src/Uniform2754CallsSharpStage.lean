import Uniform2754CallsSharp

/-! Keep success and failure on the same draw. The original width fee
is already paid in the fixed part of the price on both events. -/
namespace Uniform2754.Calls.Sharp
open Alt131 (sibC pL)
open Uniform2754.Signing Finset BigOperators
noncomputable section
set_option maxHeartbeats 550000

theorem price_le (w : Width) : R ^ (17 + rows.getD w.row 0) ≤ (price w : ℝ) := by
  have h := row_bound w.row (by cases w <;> decide)
  have r := zero_le_one.trans rate_one
  rw [pow_add,price,Rat.cast_mul]
  exact mul_le_mul bump_le h (pow_nonneg r _) ((pow_nonneg r _).trans bump_le)

variable {w : Width}

theorem padded (v : Visit w) {extra : ℕ} (h : extra ≤ allowance) :
    v.calls + extra ≤ (17 + overhead w) + v.work := by
  have := v.calls_le
  unfold overhead
  unfold allowance at h
  omega

theorem repeat_le (v : Visit w) {extra : ℕ} (h : extra ≤ allowance) :
    R ^ (v.calls + extra) ≤ (z 15 : ℝ) * (zC 0 : ℝ) := by
  have a := (caps w).2.2
  have c := v.work_le
  have d := padded v h
  have p : v.calls + extra ≤ rows.getD 15 0 + rows.getD 8 0 := by omega
  refine (pow_le_pow_right₀ rate_one p).trans ?_
  rw [pow_add]
  have r := zero_le_one.trans rate_one
  exact mul_le_mul (row_bound 15 (by decide)) (row_bound 8 (by decide))
    (pow_nonneg r _) ((pow_nonneg r _).trans (row_bound 15 (by decide)))

variable {Ω : Type} [Fintype Ω] (visit : Ω → Visit w) (extra : Ω → ℕ)
    (failed : Ω → Bool)

theorem gain_le (he : ∀ a, extra a ≤ allowance)
    (hm : (𝔼 a, R ^ (visit a).work) ≤ (Sr 0 : ℝ) * R ^ feeAt w) :
    (𝔼 a, R ^ ((visit a).calls + extra a)) ≤ (Sr 0 : ℝ) * (price w : ℝ) := by
  have e := (links w).2.2.1
  have p : 0 ≤ R := zero_le_one.trans rate_one
  calc
    _ ≤ 𝔼 a, R ^ ((17 + overhead w) + (visit a).work) := by
      exact Finset.expect_le_expect fun a _ => pow_le_pow_right₀ rate_one (padded (visit a) (he a))
    _ = R ^ (17 + overhead w) * (𝔼 a, R ^ (visit a).work) := by simp only [pow_add, mul_expect]
    _ ≤ R ^ (17 + overhead w) * ((Sr 0 : ℝ) * R ^ feeAt w) :=
      mul_le_mul_of_nonneg_left hm (pow_nonneg p _)
    _ ≤ _ := by
      rw [mul_left_comm,←pow_add,Nat.add_assoc,e]
      exact mul_le_mul_of_nonneg_left (price_le w)
        (by exact_mod_cast (zero_le_one.trans (signs.1 0 (by decide)).1))

theorem paid (he : ∀ a, extra a ≤ allowance)
    (hm : (𝔼 a, R ^ (visit a).work) ≤ (Sr 0 : ℝ) * R ^ feeAt w)
    (hf : (𝔼 a, if failed a then (1 : ℝ) else 0) ≤ (pL 0 : ℝ))
    {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    stage visit extra failed s u ≤ (price w : ℝ) * ((Sr 0 : ℝ) * s + (loss w : ℝ) * u) := by
  obtain ⟨_,_,e,_,_,_,k,_⟩ := links w
  have b := (caps w).2.1
  have r : 0 ≤ R := zero_le_one.trans rate_one
  let M := (17 + rows.getD w.row 0) + rest w + rows.getD 12 0
  have hard_le : R ^ M ≤ (price w : ℝ) * (residual w : ℝ) * (sib 0 : ℝ) := by
    unfold M
    rw [pow_add,pow_add]
    have zw := price_le w
    have t := mul_le_mul zw (residual_le w) (pow_nonneg r _) ((pow_nonneg r _).trans zw)
    exact mul_le_mul t (row_bound 12 (by decide)) (pow_nonneg r _)
      ((mul_nonneg (pow_nonneg r _) (pow_nonneg r _)).trans t)
  have pf : 0 ≤ (pL 0 : ℝ) := by
    refine le_trans ?_ hf
    exact Finset.expect_nonneg fun a _ => by split <;> simp
  have bad := (mul_le_mul_of_nonneg_left hf (pow_nonneg r M)).trans
    (mul_le_mul_of_nonneg_right hard_le pf)
  have gain := gain_le visit extra he hm
  refine le_trans ?_ (show _ ≤ (price w : ℝ) * ((Sr 0 : ℝ) * s + (loss w : ℝ) * u) from
    (add_le_add (mul_le_mul_of_nonneg_right gain hs) (mul_le_mul_of_nonneg_right bad hu)).trans
      (le_of_eq (by unfold loss; push_cast; ring)))
  rw [mul_expect,expect_mul,expect_mul,←expect_add_distrib]
  refine Finset.expect_le_expect fun a _ => ?_
  by_cases h : failed a
  · simp only [h,if_true,mul_one]
    have ha := padded (visit a) (he a)
    have hw := (visit a).work_le
    have t : (visit a).calls + extra a + sibC 0 ≤ M := by unfold M; omega
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rate_one t) hu).trans
      (le_add_of_nonneg_left (mul_nonneg (pow_nonneg r _) hs))
  · simp [h]

#print axioms paid
#print axioms repeat_le
end
end Uniform2754.Calls.Sharp
