import Uniform2754HighSourceOrderedEventOrdPinRectangle

/-! Only dates 10 through 45 contribute to the forced product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable (R : ℕ → Slice) (b : ℕ → ℚ) (raw : Pin → ℝ)
  {A : Finset Pin}

def active (t : ℕ) (A : Finset Pin) : Finset Slice :=
  univ.filter fun S => (∀ x, (t,x) ∈ A → x ∈ S) ∧
    ∀ x ∈ S, x ∉ R t ∧ (sh x ∈ S ∨ ∃ y ∈ S, sh y = x)

def completion (A : Finset Pin) : ℝ :=
  ∏ t ∈ Icc 10 45, ∑ S ∈ active R t A, dayWeight b raw A t S

theorem allowed_out (ha : A ⊆ rectangle R) (t : ℕ) (ht : t ∉ Icc 10 45) :
    allowed R 36 A t = {∅} := by
  rw [mem_Icc] at ht
  have hd : t ≤ 9 ∨ 10+36 ≤ t := by omega
  have hn (x : Site) : (t,x) ∉ A := fun h => ht (((in_rectangle R t x).mp (ha h)).1)
  ext S
  simp [allowed,hd,hn]
  rintro rfl
  simp

theorem forced_eq {N : ℕ} (hN : 45 ≤ N) (ha : A ⊆ rectangle R) :
    forced R b raw N 36 A = completion R b raw A := by
  let D (t : ℕ) := ∑ S ∈ allowed R 36 A t, dayWeight b raw A t S
  change (∏ i : Fin (N+1), D i.val) = _
  rw [Fin.prod_univ_eq_prod_range D]
  have sub : Icc 10 45 ⊆ range (N+1) := by
    intro t ht
    rw [mem_Icc] at ht
    exact mem_range.mpr (by omega)
  rw [← prod_subset sub (f := D) (by
    intro t _ ht
    simp [D,allowed_out R ha t ht,dayWeight])]
  refine prod_congr rfl fun t ht => ?_
  rw [mem_Icc] at ht
  have hd : ¬(t ≤ 9 ∨ 10+36 ≤ t) := by omega
  simp [D,allowed,active,hd]

#print axioms forced_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
