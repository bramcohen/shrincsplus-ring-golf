import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

/-! ReaderPM2752. Replacement at a fixed fibre's tuple addresses. -/
namespace Uniform2752.Reader.PM
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {D A J : Type} (e : J ↪ D)

def replaceAt (z : D → A) (v : J → A) (q : D) : A :=
  if h : ∃ j, e j = q then v h.choose else z q

theorem at_entry (z : D → A) (v : J → A) (j : J) :
    replaceAt e z v (e j) = v j := by
  have h : ∃ i, e i = e j := ⟨j,rfl⟩
  unfold replaceAt
  rw [dif_pos h, e.injective h.choose_spec]

def flipTuple (x y : J → A) (z : D → A) : D → A :=
  replaceAt e z (Equiv.swap x y (z ∘ e))

theorem read_flip (x y : J → A) (z : D → A) :
    flipTuple e x y z ∘ e = Equiv.swap x y (z ∘ e) :=
  funext fun j => at_entry e z _ j

theorem twice (x y : J → A) : Function.Involutive (flipTuple e x y) := by
  intro z
  funext q
  by_cases h : ∃ j, e j = q
  · obtain ⟨j,rfl⟩ := h
    change (flipTuple e x y (flipTuple e x y z) ∘ e) j = (z ∘ e) j
    rw [read_flip,read_flip]
    exact congrFun ((Equiv.swap x y).symm_apply_apply (z ∘ e)) j
  · simp only [flipTuple,replaceAt,dif_neg h]

variable {Z X : Type} [Fintype Z] [Fintype X]

/-- Counting each tuple suffices, including when the retained fibre is empty. -/
theorem weighted (P : Z → Prop) (v : Z → X) (m : ℕ)
    (count : ∀ x, (∑ z : Z, if P z ∧ v z = x then (1 : ℚ) else 0) = m)
    (g : X → ℚ) :
    (∑ z ∈ univ.filter P, g (v z)) = (m : ℚ) * ∑ x, g x := by
  rw [mul_sum]
  calc
    _ = ∑ z : Z, ∑ x : X, (if P z ∧ v z = x then (1 : ℚ) else 0) * g x := by
      rw [sum_filter]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : P z <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by rw [← sum_mul, count]

/-- The fibre need only be stable under changes starting inside it. -/
theorem flat [Fintype D] [Fintype A] (P : (D → A) → Prop)
    (stable : ∀ z, P z → ∀ v, P (replaceAt e z v)) (x y : J → A) :
    (∑ z, if P z ∧ z ∘ e = x then (1 : ℚ) else 0) =
      ∑ z, if P z ∧ z ∘ e = y then (1 : ℚ) else 0 := by
  refine Fintype.sum_bijective (flipTuple e x y) (twice e x y).bijective _ _ ?_
  intro z
  have hp : P (flipTuple e x y z) ↔ P z := by
    constructor
    · intro h
      have back : P (flipTuple e x y (flipTuple e x y z)) := stable _ h _
      rwa [twice e x y z] at back
    · exact fun h => stable z h _
  have hv : Equiv.swap x y (z ∘ e) = y ↔ z ∘ e = x := by
    constructor
    · intro h
      exact (Equiv.swap x y).injective (h.trans (Equiv.swap_apply_left x y).symm)
    · intro h
      rw [h, Equiv.swap_apply_left]
  simp only [hp,read_flip,hv]

#print axioms at_entry
#print axioms read_flip
#print axioms twice
#print axioms weighted
#print axioms flat
end
end Uniform2752.Reader.PM
-- Paired import measurement W22.I15.
