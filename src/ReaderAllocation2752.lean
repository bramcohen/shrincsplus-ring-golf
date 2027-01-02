import Uniform2752PlayerPathPay
import Windows93

/-! Exact allocation for the two launch columns of ReaderOuterCount2752.md.
The budget is integral after cancellation of both key factors. -/

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Allocation
open Finset
open scoped Classical
set_option autoImplicit false

variable {X : Type} [Fintype X]

private theorem mass (T : Finset X) :
    (∑ x, ind (x ∈ T)) = (T.card : ℚ) := by
  have e : univ.filter (fun x => x ∈ T) = T := by ext; simp
  calc
    _ = ((univ.filter (fun x => x ∈ T)).card : ℚ) := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold ind
      split_ifs <;> simp
    _ = _ := by rw [e]

/-- Select as many unforced misses as the budget allows. -/
theorem allocate (P U : X → Prop) (B : ℕ) :
    ∃ L : X → Prop, (∑ x, ind (L x)) ≤ (B : ℚ) ∧
      (∑ x, ind (P x ∨ (U x ∧ ¬ L x))) =
        (∑ x, ind (P x)) + max 0 ((∑ x, ind (U x ∧ ¬ P x)) - (B : ℚ)) := by
  let T := univ.filter (fun x => U x ∧ ¬ P x)
  have ht (x : X) : x ∈ T ↔ U x ∧ ¬ P x := by simp [T]
  obtain ⟨D, sub, size⟩ := exists_subset_card_eq (min_le_right B T.card)
  refine ⟨fun x => x ∈ D, ?_, ?_⟩
  · rw [mass, size]
    exact_mod_cast min_le_left B T.card
  have count : (∑ x, ind (P x ∨ (U x ∧ x ∉ D))) + (∑ x, ind (x ∈ D)) =
      (∑ x, ind (P x)) + (∑ x, ind (U x ∧ ¬ P x)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ D
    · obtain ⟨u, p⟩ := (ht x).mp (sub h)
      simp [ind, h, u, p]
    · by_cases p : P x <;> simp [ind, h, p]
  have tc : (∑ x, ind (U x ∧ ¬ P x)) = (T.card : ℚ) := by
    simpa only [ht] using mass T
  rw [mass, size, tc, Nat.cast_min] at count
  rw [tc]
  rcases le_total (B : ℚ) (T.card : ℚ) with h | h
  · rw [min_eq_left h] at count
    rw [max_eq_right (sub_nonneg.mpr h)]
    linarith
  · rw [min_eq_right h] at count
    rw [max_eq_left (sub_nonpos.mpr h)]
    linarith

end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Allocation

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Allocation
open Finset
open Short2755.Windows (floorQ)
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 2000

abbrev Half := Fin (2 ^ 128)

theorem grid {Ω : Type} [Fintype Ω] (P U : Ω → Half → Half → Prop) (n : ℕ) :
    ∃ L : Ω → Half → Half → Prop,
      (∑ o, ∑ j, ∑ k, ind (L o j k)) ≤
        ((Fintype.card Ω : ℚ) * (2 ^ 128 * 2 ^ 128)) * (6 * (n : ℚ) * floorQ ^ 2) ∧
      (∑ o, ∑ j, ∑ k, ind (P o j k ∨ (U o j k ∧ ¬ L o j k))) =
        (∑ o, ∑ j, ∑ k, ind (P o j k)) +
          max 0 ((∑ o, ∑ j, ∑ k, ind (U o j k ∧ ¬ P o j k)) -
            ((6 * n * Fintype.card Ω : ℕ) : ℚ)) := by
  obtain ⟨L, small, count⟩ := allocate
    (fun x : Ω × Half × Half => P x.1 x.2.1 x.2.2)
    (fun x => U x.1 x.2.1 x.2.2) (6 * n * Fintype.card Ω)
  simp only [Fintype.sum_prod_type] at small count
  refine ⟨fun o j k => L (o, j, k), small.trans ?_, count⟩
  apply le_of_eq
  unfold floorQ
  push_cast
  ring

end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Allocation

#print axioms Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Allocation.allocate
#print axioms Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Allocation.grid
