import Uniform2752NonceTails
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Expose a fresh word table one independent entry at a time. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

open Real
variable {W I : Type} [Fintype W] [Fintype I]

theorem rowProduct (g : W → ℝ) :
    (∑ a : I → W, exp (∑ i, g (a i))) = (∑ w, exp (g w)) ^ Fintype.card I := by
  have e (a : I → W) (s : Finset I) :
      exp (∑ i ∈ s, g (a i)) = ∏ i ∈ s, exp (g (a i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih => rw [sum_insert h, prod_insert h, exp_add, ih]
  simp_rw [e]
  rw [← Fintype.prod_sum (fun (_ : I) (w : W) => exp (g w)), prod_const, card_univ]

theorem rowMoment (hit : W → Prop) (t p : ℝ) (ht : 0 ≤ t)
    (mass : ((univ.filter hit).card : ℝ) ≤ Fintype.card W * p) :
    (∑ a : I → W, exp (t * ((univ.filter (fun i => hit (a i))).card : ℝ))) ≤
      Fintype.card (I → W) * exp (Fintype.card I * (p * (exp t - 1))) := by
  let g : W → ℝ := fun w => if hit w then t else 0
  have cnt (a : I → W) :
      t * ((univ.filter (fun i => hit (a i))).card : ℝ) = ∑ i, g (a i) := by
    unfold g
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have one : (∑ w, exp (g w)) ≤ Fintype.card W * exp (p * (exp t-1)) := by
    have cell (w : W) : exp (g w) = 1 + (if hit w then exp t-1 else 0) := by
      by_cases h : hit w <;> simp [g,h] <;> ring
    simp_rw [cell]
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
        nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have pos : 0 ≤ exp t - 1 := by linarith [Real.add_one_le_exp t]
    have h := mul_le_mul_of_nonneg_right mass pos
    have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p*(exp t-1)))
      (Nat.cast_nonneg (α := ℝ) (Fintype.card W))
    linarith
  simp_rw [cnt]
  rw [rowProduct, Fintype.card_fun, Nat.cast_pow, exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) one _

theorem expOne : exp 1 ≤ 3 := by
  have h : exp (1/8) ≤ 8/7 := by linarith [tangent (1/8)]
  have a := pow_le_pow_left₀ (exp_pos _).le h 8
  rw [← exp_nat_mul, show (8:ℕ) * (1/8 : ℝ) = 1 by norm_num] at a
  linarith

theorem bucketMoment (hit : W → Prop) (p : ℝ)
    (mass : ((univ.filter hit).card : ℝ) ≤ Fintype.card W * p)
    (size : Fintype.card I * p ≤ (2:ℝ)*(1+1/2^56)) :
    (∑ a : I → W, exp ((univ.filter (fun i => hit (a i))).card : ℝ)) ≤
      Fintype.card (I → W) * exp 6 := by
  have h := rowMoment (I := I) hit 1 p (by norm_num) mass
  simp only [one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  rw [← mul_assoc]
  have he : 0 ≤ exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  exact (mul_le_mul_of_nonneg_right size he).trans (by linarith [expOne])

#print axioms rowProduct
#print axioms rowMoment
#print axioms expOne
#print axioms bucketMoment
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
