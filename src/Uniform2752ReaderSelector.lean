import Uniform2752ReaderPreparation

/-! Positive selector tags for the reader, as in ReaderPreparation2752 §2.
The selector space may vary with the leaf. No nonzero assumption on
all leaves or all selector outcomes is required. -/
namespace Uniform2752.Reader.Prep.Leaves
open Finset Short2755.Primary.RateAudit
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K Z : Type} [Fintype Z] [DecidableEq K]
    (L : Leaves K Z) (eligible : K → Prop) {S : Z → Type}
    [∀ z, Fintype (S z)] (law : ∀ z, Law (S z))

def weight (b : Σ z, S z) : ℚ := L.p b.1 * (law b.1).wt b.2

theorem weight_nn (b : Σ z, S z) : 0 ≤ L.weight law b :=
  mul_nonneg (L.p_nn _) ((law _).pos _)

def active (b : Σ z, S z) : Prop :=
  eligible (L.key b.1) ∧ 0 < L.weight law b

theorem active_mass (k : K) (hk : eligible k) :
    ∑ b ∈ univ.filter (fun b : {x // L.active eligible law x} => L.key b.val.1 = k),
      L.weight law b.val = L.mass k := by
  let f := fun b : Σ z, S z => if L.key b.1 = k then L.weight law b else 0
  have e : ∑ b, f b = L.mass k := by
    rw [Fintype.sum_sigma, mass, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : L.key z = k
    · simp only [f, hz, if_true, weight, ← mul_sum, (law z).unit, mul_one]
    · simp [f, hz]
  have zero : ∑ b : {x // ¬ L.active eligible law x}, f b.val = 0 := by
    refine sum_eq_zero fun b _ => ?_
    dsimp [f]
    split
    · next h =>
      exact le_antisymm (le_of_not_gt fun hp =>
        b.property ⟨h.symm ▸ hk, hp⟩) (L.weight_nn law _)
    · rfl
  rw [← Fintype.sum_subtype_add_sum_subtype (L.active eligible law), zero, add_zero] at e
  rw [sum_filter]
  exact e

def select : Tags K Z where
  toLeaves := L
  B := {x // L.active eligible law x}
  w b := L.weight law b.val
  w_nn b := L.weight_nn law b.val
  tagKey b := L.key b.val.1
  live k := eligible k ∧ 0 < L.mass k
  live_pos _ h := h.2
  tag_live b := by
    refine ⟨b.property.1, ?_⟩
    rw [← L.active_mass eligible law _ b.property.1]
    exact lt_of_lt_of_le b.property.2 (single_le_sum
      (f := fun x : {y // L.active eligible law y} => L.weight law x.val)
      (fun x _ => L.weight_nn law x.val) (mem_filter.mpr ⟨mem_univ b, rfl⟩))
  tag_mass k hk := L.active_mass eligible law k hk.1

end
end Uniform2752.Reader.Prep.Leaves
