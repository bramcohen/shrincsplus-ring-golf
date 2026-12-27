import Uniform2754ChainWarmProofTraceShadowFlow
import Mathlib.Data.Nat.Choose.Sum

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §2.1 of the note Uniform2754WorkerThreeWalkGuard (the seed), arithmetic part.
`acc_eq` and `comb_eq` identify `accumulate` and `comb` with the finite sum and `Nat.choose`;
`binom_total` is the binomial theorem in the form `∑_l C(q,l)(u-1)^(q-l) = u^q` used for the
seed weights; `sum_div_le` says rounding down each summand loses mass; `seed_div` turns
`16 X ≤ 15 E d` into `16 (X / d) ≤ 15 E`. -/
namespace WarmCore.Intake.Light
open Finset Token

theorem acc_eq (f : Nat → Nat) (n : Nat) : accumulate f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, ih, sum_range_succ]

theorem comb_eq (n k : Nat) : comb n k = n.choose k := by
  induction k with
  | zero => simp [comb]
  | succ k ih =>
    rw [comb, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel]
    omega

theorem binom_total (q u : Nat) (hu : 1 ≤ u) :
    ∑ l ∈ range (q+1), comb q l * (u-1)^(q-l) = u^q := by
  have h := add_pow 1 (u-1) q
  rw [show 1 + (u-1) = u by omega] at h
  rw [h]
  apply sum_congr rfl
  intro l _
  simp [comb_eq, mul_comm]

theorem sum_div_le {ι : Type} (s : Finset ι) (f : ι → Nat) (d : Nat) (hd : 0 < d) :
    ∑ i ∈ s, f i / d ≤ (∑ i ∈ s, f i) / d := by
  rw [Nat.le_div_iff_mul_le hd, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _

theorem seed_div (X d E : Nat) (hd : 0 < d) (h : 16 * X ≤ 15 * E * d) :
    16 * (X / d) ≤ 15 * E := by
  have h1 : 16 * (X / d) * d ≤ 16 * X := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self X d)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h) hd

#print axioms acc_eq
#print axioms comb_eq
#print axioms binom_total
#print axioms sum_div_le
#print axioms seed_div
end WarmCore.Intake.Light
