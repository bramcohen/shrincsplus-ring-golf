import Uniform2754CallsSharpStage

/-! Reuse the frame transitions and the same run function, replacing only
the bounds at which the continuation costs have to be estimated. -/
namespace Uniform2754.Calls.Sharp
open Retry (Frame Attempt run skipMass oldBill)
open Uniform2754.Signing (z)
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 1600000

variable {H Ω : Type} [Fintype Ω]

structure Law (draw : Ω → Frame H) (j : ℕ) : Prop where
  skip : (𝔼 x, (draw x).skipped) ≤ (skipMass j : ℝ)
  newBound : ∀ w, (𝔼 x, (draw x).newCost w (U (j+1))) ≤
    (freshBill w (U (j+1)) : ℝ)
  oldBound : (𝔼 x, (draw x).oldCost (U (j+1))) ≤ (oldBill j (U (j+1)) : ℝ)

private theorem pay_mono (a : Attempt H) {u : H → ℝ} {b : ℝ}
    (hu : ∀ h, u h ≤ b) : a.pay u ≤ a.pay (fun _ => b) := by
  unfold Attempt.pay
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans rate_one) _)
  cases a.retry with
  | none => exact le_rfl
  | some h => exact hu h

private theorem split_pay (x : Frame H) {v u : H → ℝ} {a b : ℝ}
    (hv : ∀ h, v h ≤ a) (hu : ∀ h, u h ≤ b) :
    x.pay v u ≤ x.skipped * a + x.newCost .w16 b + x.newCost .w32 b +
        x.newCost .w64 b + x.oldCost b := by
  cases x with
  | skip h => simpa [Frame.pay,Frame.skipped,Frame.newCost,Frame.oldCost] using hv h
  | fresh w t =>
    cases w <;> simpa [Frame.pay,Frame.skipped,Frame.newCost,Frame.oldCost] using pay_mono t hu
  | old t => simpa [Frame.pay,Frame.skipped,Frame.newCost,Frame.oldCost] using pay_mono t hu

theorem Law.bound {draw : Ω → Frame H} {j : ℕ} (law : Law draw j) (hj : j < 26)
    {v u : H → ℝ} (hv : ∀ h, v h ≤ (U j : ℝ))
    (hu : ∀ h, u h ≤ (U (j+1) : ℝ)) :
    R * (𝔼 x, (draw x).pay v u) ≤ (U j : ℝ) := by
  have ha : 0 ≤ (U j : ℝ) := by exact_mod_cast zero_le_one.trans (Sharp.bound.1 j hj.le)
  have e : (𝔼 x, (draw x).pay v u) ≤ (combined j (U j) (U (j+1)) : ℝ) := by
    refine (Finset.expect_le_expect (s := Finset.univ) fun x _ =>
      split_pay (draw x) hv hu).trans ?_
    rw [expect_add_distrib,expect_add_distrib,expect_add_distrib,expect_add_distrib,←expect_mul]
    unfold combined
    rw [Rat.cast_add,Rat.cast_add,Rat.cast_add,Rat.cast_add,Rat.cast_mul]
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right law.skip ha) (law.newBound .w16))
      (law.newBound .w32)) (law.newBound .w64)) law.oldBound
  by_cases c : 0 ≤ (combined j (U j) (U (j+1)) : ℝ)
  case neg =>
    exact (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans rate_one)
      (e.trans (le_of_not_ge c))).trans ha
  refine (mul_le_mul_of_nonneg_left e (zero_le_one.trans rate_one)).trans ?_
  refine (mul_le_mul_of_nonneg_right Alias29.Signing.rate_le c).trans ?_
  rw [← Rat.cast_mul]
  exact Rat.cast_le.mpr (Sharp.bound.2.2.1 j hj)

theorem run_le (draw : ℕ → ℕ → H → Ω → Frame H)
    (law : ∀ n j h, j < 26 → Law (draw n j h) j)
    (n j : ℕ) (hj : j ≤ 26) (h : H) : run draw n j h ≤ (U j : ℝ) := by
  induction n generalizing j h with
  | zero => simpa [run] using (Rat.cast_le (K := ℝ)).mpr (Sharp.bound.1 j hj)
  | succ n ih =>
    rw [run]
    split
    · rename_i lt
      exact (law n j h lt).bound lt (ih j hj) (ih _ lt)
    · simpa using (Rat.cast_le (K := ℝ)).mpr (Sharp.bound.1 j hj)

theorem moment (draw : ℕ → ℕ → H → Ω → Frame H)
    (law : ∀ n j h, j < 26 → Law (draw n j h) j)
    (n : ℕ) (h : H) {top : ℝ} (ht : 0 ≤ top) (htop : top ≤ (z 0 : ℝ)) :
    top * R * run draw n 0 h < (2 : ℝ)^16 := by
  have hr := zero_le_one.trans rate_one
  have hU : 0 ≤ (U 0 : ℝ) := by exact_mod_cast zero_le_one.trans (Sharp.bound.1 0 (by decide))
  refine (mul_le_mul_of_nonneg_left (run_le draw law n 0 (by decide) h)
    (mul_nonneg ht hr)).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul htop Alias29.Signing.rate_le hr (ht.trans htop)) hU).trans_lt ?_
  have htight : z 0 * Alt131.ZR * U 0 < 2^16 :=
    Sharp.bound.2.2.2.1.trans Sharp.bound.2.2.2.2
  exact_mod_cast htight

#print axioms moment
end
end Uniform2754.Calls.Sharp
