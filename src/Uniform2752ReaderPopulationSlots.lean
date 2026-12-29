import Uniform2752PlayerPathReal

/-! Each projected place either uses its own middle hit or belongs
to one of 26 positions of a sign marker. Count the markers through
their disjoint padding slots before summing over the population. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2000

theorem slot_count {P M R S : Type} [Fintype P] [Fintype M] [Fintype R] [Fintype S]
    (place : P ↪ (M ⊕ (R × Fin 26))) (pads : (R × Fin 3115008) ↪ S) :
    119808 * (Fintype.card P : ℚ) ≤ Fintype.card S + 119808 * (Fintype.card M : ℚ) := by
  have a := Fintype.card_le_of_embedding place
  have b := Fintype.card_le_of_embedding pads
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at a
  rw [Fintype.card_prod, Fintype.card_fin] at b
  have c : 119808 * Fintype.card P ≤ Fintype.card S + 119808 * Fintype.card M := by omega
  exact_mod_cast c

variable {Z : Type} [Fintype Z]

theorem slot_total (live : Z → Prop) (K star mid : Z → ℚ) (ε : ℚ)
    (size : (Fintype.card {z // ¬ live z} : ℚ) = ε * Fintype.card Z)
    (on : ∀ z, live z → 119808 * K z ≤ star z + 119808 * mid z)
    (off : ∀ z, ¬ live z → K z ≤ 26 * 2^40 ∧ 0 ≤ star z ∧ 0 ≤ mid z) :
    119808 * (∑ z, K z) ≤ (∑ z, star z) + 119808 * (∑ z, mid z) +
      3115008 * 2^40 * ε * (Fintype.card Z : ℚ) := by
  have pw (z : Z) : 119808 * K z ≤ star z + 119808 * mid z +
      (if ¬ live z then 3115008 * 2^40 else 0) := by
    by_cases h : live z
    · rw [if_neg (not_not.mpr h), add_zero]
      exact on z h
    · rw [if_pos h]
      obtain ⟨a,b,c⟩ := off z h
      linarith
  have count : (∑ z : Z, if ¬ live z then (3115008 * 2^40 : ℚ) else 0) =
      3115008 * 2^40 * ε * Fintype.card Z := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun z => ¬ live z)]
    have full : (∑ z : {z // ¬ live z}, if ¬ live z.val then (3115008 * 2^40 : ℚ) else 0) =
        ∑ _z : {z // ¬ live z}, (3115008 * 2^40 : ℚ) :=
      sum_congr rfl fun z _ => if_pos z.property
    have zero : (∑ z : {z // ¬ ¬ live z}, if ¬ live z.val then (3115008 * 2^40 : ℚ) else 0) = 0 :=
      sum_eq_zero fun z _ => if_neg z.property
    rw [full, zero, add_zero, sum_const, card_univ, nsmul_eq_mul, size]
    ring
  have h := sum_le_sum (s := univ) (fun z _ => pw z)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, count] at h
  exact h

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population
