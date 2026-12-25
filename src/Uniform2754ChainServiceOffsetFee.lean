import Uniform2754ChainServiceOffsetEnvelope
import Uniform2754ChainServiceNewPrefixFee

/-! The fee side of the offset repair (CHECKLIST 1.3a).  A positive offset only lowers the
expected excess, so `workloadOff ≤ workload`, and the existing `fits` thresholds, `overhead_ok`
and `Line.bill` (hence `rowsOK`, `cover`, `sheet`, which only use `bill`) carry over unchanged.
`envelopeOff_paid` is the pipeline: shifted check, `fits` and `bill` give the expected cost
bound `out / S`. -/
section
namespace Uniform2753.Service.Fee
open ShrincsGolfCandidate.Match Finset BigOperators
open Alias29.SearchCost (S S_pos Pl Sq Ky grid grid_ok cost)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

theorem tail_nonneg {m : ℕ} (hm : 0 < m) (n k : ℕ) : 0 ≤ tail m n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [tail]
  | succ n ih =>
    cases k with
    | zero => simp [tail]
    | succ k =>
      rw [tail]
      have hp : 0 < (m:ℝ) := by positivity
      have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
      field_simp
      nlinarith [ih k, ih (k+1), mul_nonneg (ih (k+1)) (sub_nonneg.mpr mp)]

theorem excess_succ_le {m : ℕ} (hm : 0 < m) (n k : ℕ) : excess m n (k+1) ≤ excess m n k := by
  have h := excess_diff hm n k
  have t := tail_nonneg hm n (k+1)
  linarith only [h, t]

theorem excess_add_le {m : ℕ} (hm : 0 < m) (n k j : ℕ) : excess m n (k+j) ≤ excess m n k := by
  induction j with
  | zero => simp
  | succ j ih => exact (excess_succ_le hm n (k+j)).trans ih

/-- Offsets only lower the workload. -/
theorem workloadOff_le {m : ℕ} (hm : 0 < m) (C b : ℕ) (k : ℕ → ℕ) :
    workloadOff C m b k ≤ workload C m b := by
  unfold workloadOff workload
  exact sum_le_sum fun s _ => excess_add_le hm _ b (k (s+1))

theorem Line.f_mono (l : Line) (pos : 0 < l.scale) {x y : ℝ} (h : x ≤ y) : l.f x ≤ l.f y := by
  have sp := S_pos
  have hp : 0 < (l.scale:ℝ) := by positivity
  unfold Line.f
  have : 0 ≤ (l.slope:ℝ) / ((S:ℝ) * l.scale) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h this]

/-- Pipeline: the shifted line check, `fits` and `bill` bound the expected cost by `out / S`. -/
theorem envelopeOff_paid {C m T b d out : ℕ} (hm : 0 < m) (hc : 0 < C) (ht : 0 < T)
    [NeZero m] (l : Line) (pos : 0 < l.scale) (k : ℕ → ℕ) (hk : ∀ i, i < 2 → k i = 0)
    {z : ℝ} {zn : ℕ} (hz : 0 ≤ z) (hzn : z*S ≤ zn) {A B : List ℕ} (ha : C < A.length)
    (hb : C < B.length) (ok : l.checkOff m k 2 (grid Nat.mul zn C A B) = true)
    (fit : fits m C b d = true) (bill : l.bill m T d out = true) :
    (𝔼 h : Tape C (Fin m), cost z A B (reach h T)) ≤ (out:ℝ) / S := by
  have e1 := envelopeOff hc ht (b := b) l pos k hk hz hzn ha hb ok
  have e2 : ((T-1+b:ℕ):ℝ) + workloadOff C m b k ≤ T + (d:ℝ)/S :=
    (add_le_add le_rfl (workloadOff_le hm C b k)).trans (overhead_ok hm fit ht)
  have e3 : ((T-1+b:ℕ):ℝ) + workload C m b ≤ T + (d:ℝ)/S := by
    simpa using overhead_ok hm fit ht
  have p := Line.paid (C := C) (b := b) pos e3 bill
  refine e1.trans (le_trans (l.f_mono pos ?_) p)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (workloadOff_le hm C b k)) (Nat.cast_nonneg m)

#print axioms envelopeOff_paid
end
end Uniform2753.Service.Fee
end
