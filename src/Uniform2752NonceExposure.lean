import Uniform2752NonceTails
import Mathlib.Data.Fintype.BigOperators

/-! Sum the centered increments over prefix fibres. The square budget is
computed with both clipped buckets charged for the changed entry. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 5000

open Real

theorem centerFibres {Z B : Type} [Fintype Z] [Fintype B] [DecidableEq B]
    (proj : Z → B) (old : B → ℝ) (nextVal : Z → ℝ)
    (mean : ∀ b, (∑ z ∈ univ.filter (fun z => proj z = b), nextVal z) =
      ((univ.filter (fun z => proj z = b)).card : ℝ) * old b) :
    (∑ z, exp (old (proj z)) * (nextVal z - old (proj z))) = 0 := by
  rw [← sum_fiberwise (s := univ) (g := proj)]
  refine sum_eq_zero fun b _ => ?_
  let s := univ.filter (fun z => proj z = b)
  calc
    _ = ∑ z ∈ s, exp (old b) * (nextVal z - old b) := by
      refine sum_congr rfl fun z hz => ?_
      rw [(mem_filter.mp hz).2]
    _ = 0 := by
      rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
      unfold s
      rw [mean b, sub_self, mul_zero]

def fee : ℝ := 1/2^128
def scale : ℝ := 2^150
def cap : ℝ := 2^31 * fee
def changeBound (u w : ℝ) := scale * (2*cap*(u+w))

theorem smallChange {u w : ℝ} (hu : u ≤ 2^20 * fee) (hw : w ≤ 2^20 * fee) :
    changeBound u w ≤ 1/2 := by
  unfold changeBound scale cap
  unfold fee at *
  linarith

theorem squareBudget (n : ℕ) (u w : ℕ → ℝ)
    (hu : (∑ i ∈ range n, u i) = 1) (hw : (∑ i ∈ range n, w i) = 1)
    (bu : ∀ i < n, u i ∈ Set.Icc 0 (2^20 * fee))
    (bw : ∀ i < n, w i ∈ Set.Icc 0 (2^20 * fee)) :
    (∑ i ∈ range n, 2*(changeBound (u i) (w i))^2) ≤ 8 := by
  have pw (i) (hi : i ∈ range n) :
      2*(changeBound (u i) (w i))^2 ≤ 4*(u i+w i) := by
    have a := bu i (mem_range.mp hi)
    have b := bw i (mem_range.mp hi)
    have l := add_nonneg a.1 b.1
    have r := add_le_add a.2 b.2
    have m := mul_nonneg l (sub_nonneg.mpr r)
    unfold changeBound scale cap fee
    unfold fee at m
    linarith
  refine (sum_le_sum pw).trans ?_
  rw [← mul_sum, sum_add_distrib, hu, hw]
  norm_num

theorem deviation {H avg : ℝ} (low : avg ≤ 63/64 * fee) (high : fee < H) :
    65536 ≤ scale * (H-avg) := by
  unfold scale
  unfold fee at high low
  linarith

theorem clippedTail {Z : Type} [Fintype Z] (n : ℕ) (u w : ℕ → ℝ)
    (hu : (∑ i ∈ range n, u i) = 1) (hw : (∑ i ∈ range n, w i) = 1)
    (bu : ∀ i < n, u i ∈ Set.Icc 0 (2^20 * fee))
    (bw : ∀ i < n, w i ∈ Set.Icc 0 (2^20 * fee))
    (R : ℕ → Z → ℝ) (avg : ℝ) (low : avg ≤ 63/64 * fee)
    (init : ∀ z, R 0 z = avg)
    (bounded : ∀ i < n, ∀ z, |R (i+1) z - R i z| ≤ 2*cap*(u i+w i))
    (center : ∀ i < n, (∑ z, exp (scale * (R i z - avg)) *
      (scale * (R (i+1) z - avg) - scale * (R i z - avg))) = 0) :
    ((univ.filter (fun z => fee < R n z)).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^4095 := by
  let X := fun i z => scale * (R i z - avg)
  have step (i) (h : i < n) (z) :
      |X (i+1) z - X i z| ≤ changeBound (u i) (w i) := by
    unfold X changeBound
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (show 0 < scale by
      unfold scale; positivity)]
    exact mul_le_mul_of_nonneg_left (bounded i h z) (by unfold scale; positivity)
  refine collisionTail X (fun i => changeBound (u i) (w i)) n _
    (fun z => by simp [X,init]) ?_ ?_ center (squareBudget n u w hu hw bu bw)
    (fun z h => deviation low h)
  · exact fun i h z => (le_abs_self _).trans ((step i h z).trans
      (smallChange (bu i h).2 (bw i h).2))
  · intro i h z
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (step i h z) 2

#print axioms centerFibres
#print axioms smallChange
#print axioms squareBudget
#print axioms deviation
#print axioms clippedTail
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
