import Uniform2754HighSourceOrderedEventOrdPinTransport
import Mathlib.Tactic.Linarith

/-! Group the excess by the exact set of pins carried by nonsingleton
branches. Retain the price for all other pins inside the family sum. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset
open scoped Classical
noncomputable section

variable {ι α : Type} [DecidableEq α] (S : Finset ι) (pins : ι → Finset α)

def groups := (S.biUnion fun y => (pins y).powerset).erase ∅

theorem mem_groups {A : Finset α} :
    A ∈ groups S pins ↔ A ≠ ∅ ∧ ∃ y ∈ S, A ⊆ pins y := by
  simp [groups]

theorem regroup (term : ι → Finset α → ℝ) :
    ∑ y ∈ S, ∑ A ∈ (pins y).powerset.erase ∅, term y A =
      ∑ A ∈ groups S pins, ∑ y ∈ S.filter (fun y => A ⊆ pins y), term y A := by
  have he (y : ι) (hy : y ∈ S) :
      (pins y).powerset.erase ∅ = (groups S pins).filter (fun A => A ⊆ pins y) := by
    ext A
    simp only [mem_filter,mem_erase,mem_powerset,mem_groups]
    exact ⟨fun h => ⟨⟨h.1,y,hy,h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  calc
    _ = ∑ y ∈ S, ∑ A ∈ groups S pins, if A ⊆ pins y then term y A else 0 := by
      refine sum_congr rfl fun y hy => ?_
      rw [he y hy,sum_filter]
    _ = _ := by rw [sum_comm]; simp only [sum_filter]

variable {S pins} {J cap : ι → ℝ} {term : ι → Finset α → ℝ}

theorem excess_groups
    (ht : ∀ y ∈ S, J y ≤ ∑ A ∈ (pins y).powerset, term y A)
    (hn : ∀ y ∈ S, ∀ A ∈ (pins y).powerset.erase ∅, 0 ≤ term y A) :
    ∑ y ∈ S, excess J cap y ≤ (∑ y ∈ S, excess (fun y => term y ∅) cap y) +
      ∑ A ∈ groups S pins, ∑ y ∈ S.filter (fun y => A ⊆ pins y), term y A := by
  rw [← regroup S pins term,← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  have h := ht y hy
  rw [← sum_erase_add _ _ (empty_mem_powerset _)] at h
  unfold excess
  apply max_le
  · linarith [le_max_left (term y ∅ - cap y) (0 : ℝ)]
  · exact add_nonneg (le_max_right _ _) (sum_nonneg (hn y hy))

theorem excess_majorant {weight : Finset α → ℝ} {price : ι → Finset α → ℝ}
    {Z : Finset α → ℝ}
    (ht : ∀ y ∈ S, J y ≤ ∑ A ∈ (pins y).powerset, term y A)
    (hn : ∀ y ∈ S, ∀ A ∈ (pins y).powerset.erase ∅, 0 ≤ term y A)
    (hw : ∀ A ∈ groups S pins, 0 ≤ weight A)
    (hm : ∀ A ∈ groups S pins, ∀ y ∈ S, A ⊆ pins y → term y A ≤ weight A * price y A)
    (hz : ∀ A ∈ groups S pins, ∑ y ∈ S.filter (fun y => A ⊆ pins y), price y A ≤ Z A) :
    ∑ y ∈ S, excess J cap y ≤ (∑ y ∈ S, excess (fun y => term y ∅) cap y) +
      ∑ A ∈ groups S pins, weight A * Z A := by
  apply (excess_groups (cap := cap) ht hn).trans
  refine add_le_add_right (sum_le_sum fun A hA => ?_) _
  apply le_trans _ (mul_le_mul_of_nonneg_left (hz A hA) (hw A hA))
  rw [mul_sum]
  exact sum_le_sum fun y hy => hm A hA y (mem_filter.mp hy).1 (mem_filter.mp hy).2

#print axioms excess_majorant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
