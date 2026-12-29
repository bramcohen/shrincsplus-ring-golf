import Uniform2752ReaderAccounts

/-! Convert one estimate per suffix step into each live fee sum.
The hit side of an account is a count, so this comparison is made
before summing the steps. The inactive contribution is zero. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Outer.Joint.ExtMeterB
open Outer.Joint.ExtMeterB.Seed (ind)
open InputBill (low mid high)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

variable {W : Type} [Fintype W] {n : ℕ}
    (live : W → Prop) (b : W → Fin n → Bid) (hit : W → ℕ → Prop)

def StepBound (part : Bid → Prop) (rate : Bid → ℚ) : Prop :=
  ∀ i : Fin n,
    (∑ w, if live w then ind (hit w i.val ∧ part (b w i)) else 0) ≤
      ∑ w, if live w then rate (b w i) else 0

theorem sum_steps (part : Bid → Prop) (rate : Bid → ℚ)
    (bound : StepBound live b hit part rate) :
    (∑ w, if live w then InputBill.count (b w) (hit w) part else 0) ≤
      ∑ w, if live w then ∑ i, rate (b w i) else 0 := by
  have step := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [sum_comm, sum_comm (f := fun i w => if live w then rate (b w i) else 0)] at step
  have eq (w : W) (f : Fin n → ℚ) :
      (∑ i, if live w then f i else 0) = if live w then ∑ i, f i else 0 := by
    by_cases h : live w <;> simp [h]
  simpa only [InputBill.count, eq] using step

variable {sz : ShrincsGolf.Sizes} {K : Type} (v : W → Fin n → Snapshot sz K)

def kept (w : W) := (ofWalk (v w) (b w) (hit w)).keep (live w)

theorem low_sum (bound : StepBound live b hit low Bid.lowFee) :
    (∑ w, (kept live b hit v w).D0) ≤ ∑ w, (kept live b hit v w).H0 := by
  simpa only [kept, keep, apply_ite, ofWalk, blank] using
    sum_steps live b hit low Bid.lowFee bound

theorem high_sum (bound : StepBound live b hit high Bid.highFee) :
    (∑ w, (kept live b hit v w).A) ≤ ∑ w, (kept live b hit v w).Hu := by
  simpa only [kept, keep, apply_ite, ofWalk, blank] using
    sum_steps live b hit high Bid.highFee bound

theorem middle_sum (γ : ℚ)
    (bound : StepBound live b hit mid (fun x => if mid x then γ else 0)) :
    (∑ w, (kept live b hit v w).M) ≤ γ * ∑ w, (kept live b hit v w).Z := by
  rw [mul_sum]
  have eq (w : W) : γ * (kept live b hit v w).Z =
      if live w then ∑ i, if mid (b w i) then γ else 0 else 0 := by
    by_cases h : live w
    · simp only [kept, keep, h, if_true, ofWalk, count_price, mid]
      refine sum_congr rfl fun i _ => ?_
      have agree (p : Prop) (d e : Decidable p) : @ite ℚ p d γ 0 = @ite ℚ p e γ 0 := by
        rw [Subsingleton.elim d e]
      exact agree _ _ _
    · simp [kept, keep, h, blank]
  simp only [eq]
  simpa only [kept, keep, apply_ite, ofWalk, blank] using
    sum_steps live b hit mid (fun x => if mid x then γ else 0) bound

end
end Uniform2754.Compiler.Tape.ReaderService.Account
