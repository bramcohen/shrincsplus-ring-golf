import Uniform2754LightSlotDot
import Uniform2754LightCostSwap
import Uniform2754ChainRadiusProofJointShiftArrPoly

/-! UNTESTED. The sum of all coefficients bounds every digit, including
those outside the desired row. This also covers the all-zero weight table. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Contacts Paths Paired.Duty.RefinedGate
open Paired (Window blockProduct)
open Uniform2754.LightSlot Uniform2754.LightCost
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

private def dotPoly (q n : ℕ) (f : ℕ → ℕ) : Polynomial ℕ :=
  ∑ e ∈ range (n+1), C (f e) * Polynomial.X^(q*e)

private theorem dot_eval (q n R : ℕ) (f : ℕ → ℕ) :
    (dotPoly q n f).eval R = sumTo (fun e => f e * R^(q*e)) (n+1) := by
  simp only [dotPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sumTo_eq_range]

private theorem dot_coeff (P : Polynomial ℕ) (q n : ℕ) (f : ℕ → ℕ) :
    (P * dotPoly q n f).coeff ((q+1)*n) =
      sumTo (fun e => P.coeff (e+(q+1)*(n-e)) * f e) (n+1) := by
  rw [dotPoly, mul_sum, finsetSum_coeff, sumTo_eq_range]
  refine sum_congr rfl fun e he => ?_
  have h : e ≤ n := Nat.le_of_lt_succ (mem_range.mp he)
  have shift : q*e + (e+(q+1)*(n-e)) = (q+1)*n := by
    rw [← add_assoc, ← Nat.succ_mul, ← Nat.mul_add, Nat.add_sub_of_le h]
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega),
    show (q+1)*n-q*e = e+(q+1)*(n-e) by omega, mul_comm]

private theorem dot_read (P : Polynomial ℕ) (R i : ℕ) (big : P.eval 1 < R) :
    P.eval R / R^i % R = P.coeff i := by
  have digit (z j : ℕ) : _root_.Alias29.Radix.unpack R z j = z / R^j % R := by
    induction j generalizing z with
    | zero => simp [_root_.Alias29.Radix.unpack]
    | succ j ih =>
      rw [_root_.Alias29.Radix.unpack, ih, Nat.div_div_eq_div_mul, pow_succ']
  rw [← digit, readEval P R i big]

theorem slotDot_eq (u b q n : ℕ) (w : Window) (f : ℕ → ℕ) :
    slotDot q (q-w.k-w.x-w.y-w.z) w.y w.z w.ty w.tz (num u b) (den u b / 4096) n f =
      sumTo (fun e => incomingWord u b q w (e+(q+1)*(n-e)) * f e) (n+1) := by
  let P := arrivalPoly w u b q * dotPoly q n f
  let R := 1 + Paired.Duty.RefinedGate.integerBlock w u b q 1 1 * sumTo f (n+1)
  have big : P.eval 1 < R := by
    have fw : (dotPoly q n f).eval 1 = sumTo f (n+1) := by
      rw [dot_eval]
      simp only [one_pow, mul_one]
    unfold P R
    rw [eval_mul, arrivalEval, one_pow, fw, Nat.add_comm 1]
    exact Nat.lt_succ_self _
  have mass (E L : ℕ) :
      slotMass (q-w.k-w.x-w.y-w.z) w.y w.z w.ty w.tz (num u b) (den u b / 4096) E L =
        Paired.Duty.RefinedGate.integerBlock w u b q E L := by
    simp only [Paired.Duty.RefinedGate.integerBlock, blockProduct, Paired.Duty.erased, one_pow, one_mul] <;> rfl
  have h := dot_read P R ((q+1)*n) big
  rw [show P = arrivalPoly w u b q * dotPoly q n f from rfl, eval_mul, arrivalEval,
    dot_eval, dot_coeff] at h
  simp only [slotDot, mass, incomingWord, arrivalRead]
  exact h

theorem costN_slotDot (u b q n D R : ℕ) (w : Window)
    (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) :
    costN D R q w.k w.x n (incomingWord u b q w) W F =
      if w.k+w.x+n ≤ q then D^(q-n) * R^(q-(w.k+n)) *
        slotDot q (q-w.k-w.x-w.y-w.z) w.y w.z w.ty w.tz (num u b) (den u b / 4096)
          n (eWeight w.k n W F)
      else 0 := by
  rw [costN_by_e, slotDot_eq]

#print axioms slotDot_eq
#print axioms costN_slotDot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
