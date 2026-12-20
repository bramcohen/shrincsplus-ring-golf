import Uniform2754HighSourceOrderedEventOrdPinDegree

/-! Retain the nonempty terms of an edge before adding a paid mark. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {f g : PinFlow α} {w : α → PinFlow β}

def activePart (f : PinFlow α) : PinFlow α :=
  ⟨fun U => if U = ∅ then 0 else f.coeff U⟩

theorem activePart_mono (h : f ≤ g) : activePart f ≤ activePart g := by
  apply le_def.mpr
  intro U
  simp only [activePart]
  split_ifs
  · exact le_rfl
  · exact le_def.mp h U

theorem activePart_nonneg (h : 0 ≤ f) : 0 ≤ activePart f := by
  apply le_def.mpr
  intro U
  simp only [zero_coeff,activePart]
  split_ifs
  · exact le_rfl
  · exact coeff_nonneg h U

theorem project_active (D : Finset α) (hw : ∀ i, ofDegree 1 (w i)) :
    project D w (activePart f) = activePart (project D w f) := by
  ext A
  rw [project_degree D hw]
  change _ = if A = ∅ then 0 else (project D w f).coeff A
  split_ifs with h
  · refine sum_eq_zero fun U hU => ?_
    have e : U = ∅ := card_eq_zero.mp (by rw [(mem_powersetCard.mp hU).2,h,card_empty])
    simp [activePart,e]
  · rw [project_degree D hw]
    refine sum_congr rfl fun U hU => ?_
    have e : U ≠ ∅ := fun hu => h (card_eq_zero.mp (by
      rw [← (mem_powersetCard.mp hU).2,hu,card_empty]))
    simp [activePart,e]

theorem cluster_mono (h : f ≤ g) : cluster f ≤ cluster g := by
  apply le_def.mpr
  intro U
  simp only [cluster]
  split_ifs
  · exact le_rfl
  · exact le_def.mp h U

theorem project_one (D : Finset α) (w : α → PinFlow β) : project D w 1 = 1 := by
  simpa only [map_one] using project_C D w 1

theorem project_zero (D : Finset α) (w : α → PinFlow β) : project D w 0 = 0 := by
  simpa only [map_zero] using project_C D w 0

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
