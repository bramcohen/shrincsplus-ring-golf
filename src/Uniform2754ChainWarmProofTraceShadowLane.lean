import Uniform2754ChainWarmProofTraceShadowRun
import Mathlib.Data.Nat.ModEq

namespace WarmCore.Intake.Shadow
open Finset

/-- The digit at m before carries. The mass w bounds both the coefficient
and the lower remainder in units of the preceding digit. -/
def Lane (B m z c w : ℕ) : Prop :=
  c ≤ w ∧ ∃ r, r*B ≤ w*B^m ∧ z ≡ r + B^m*c [MOD B^(m+1)]

namespace Lane
variable {B m z c w y d u : ℕ}

theorem read (h : Lane B m z c w) (cap : w < B) : z / B^m % B = c := by
  obtain ⟨hc,r,hr,he⟩ := h
  have hp : 0 < B^m := pow_pos (by omega) _
  have hl : r < B^m := by
    have hlt := lt_of_le_of_lt hr (Nat.mul_lt_mul_of_pos_right cap hp)
    rw [Nat.mul_comm B (B^m)] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  rw [pow_succ] at he
  change z % (B^m * B) = _ at he
  rw [← Nat.mod_mul_right_div_self, he, Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hl, zero_add, Nat.mod_eq_of_lt (by omega)]

theorem add (h : Lane B m z c w) (g : Lane B m y d u) :
    Lane B m (z+y) (c+d) (w+u) := by
  obtain ⟨hc,r,hr,he⟩ := h
  obtain ⟨hd,s,hs,hf⟩ := g
  refine ⟨Nat.add_le_add hc hd, r+s, ?_, ?_⟩
  · rw [add_mul, add_mul]; exact Nat.add_le_add hr hs
  · rw [mul_add, add_add_add_comm r s]
    exact he.add hf

theorem scale (a : ℕ) (h : Lane B m z c w) : Lane B m (a*z) (a*c) (a*w) := by
  obtain ⟨hc,r,hr,he⟩ := h
  refine ⟨Nat.mul_le_mul_left a hc, a*r, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left a hr
  · rw [mul_left_comm (B^m) a, ← mul_add]
    exact he.mul_left a

theorem sum {ι : Type} (s : Finset ι) (Z C W : ι → ℕ)
    (h : ∀ i ∈ s, Lane B m (Z i) (C i) (W i)) :
    Lane B m (∑ i ∈ s, Z i) (∑ i ∈ s, C i) (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨le_rfl, 0, by simp, by simp [Nat.ModEq]⟩
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem monomial (hB : 0 < B) (m i a : ℕ) :
    Lane B m (a*B^i) (if i = m then a else 0) a := by
  rcases lt_trichotomy i m with h|h|h
  · rw [if_neg (ne_of_lt h)]
    refine ⟨Nat.zero_le _, a*B^i, ?_, by simp [Nat.ModEq]⟩
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB h)
  · subst i
    exact ⟨by simp, 0, by simp, by simp [Nat.ModEq, mul_comm]⟩
  · rw [if_neg (ne_of_gt h)]
    refine ⟨Nat.zero_le _, 0, by simp, ?_⟩
    simp only [mul_zero, add_zero]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow B h) _)

theorem replace (h : Lane B m z c w) (e : y ≡ z [MOD B^(m+1)]) : Lane B m y c w := by
  obtain ⟨hc,r,hr,he⟩ := h
  exact ⟨hc,r,hr,e.trans he⟩

#print axioms read
#print axioms monomial
end Lane
end WarmCore.Intake.Shadow
