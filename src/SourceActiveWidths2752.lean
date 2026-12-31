import SourceFinalCheck2752

/-! ActiveWidths2752.md. The direct numerator comparison is independent. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Radius.Reuse.Later.Walk2752
open Radius.Reuse.Later.Walk2752.Source2752
open RetainPacked2752.Content (shiftUnion_eq)
open RetainPacked2752.LaneFold (laneUnion_eq)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

theorem finalWidths_iff (t : Fin 28) :
    finalWidths t = true ↔ ∀ i : Fin 3, singleWalk t i ≤ firstLimit t i := by
  have eq : finalWidths t = checkWidths t := by
    simp only [finalWidths, finalUnion_eq, scanUnion_eq, selectedUnion_eq,
      adaptiveUnion_eq, laneUnion_eq, shiftUnion_eq, checkWidths, separateWalk]
  rw [eq, checkWidths_iff]

#print axioms finalWidths_iff

def activeWidth (k : Fin 23) : Fin 28 := ⟨k.val + 5, by omega⟩

def widthBatch : Bool := (List.finRange 23).all (fun k => finalWidths (activeWidth k))

theorem widthBatch_iff : widthBatch = true ↔ WalkChecks := by
  rw [widthBatch, List.all_eq_true]
  constructor
  · intro h t ht
    let k : Fin 23 := ⟨t.val - 5, by omega⟩
    have eq : activeWidth k = t := by
      apply Fin.ext
      change t.val - 5 + 5 = t.val
      omega
    have hk : finalWidths (activeWidth k) = true := h k (by simp)
    rw [eq] at hk
    exact (finalWidths_iff t).mp hk
  · intro h k _
    apply (finalWidths_iff (activeWidth k)).mpr
    exact h (activeWidth k) (by unfold activeWidth; dsimp; omega)

#print axioms widthBatch_iff

theorem widthBatch_sound (h : widthBatch = true) : WalkNumerators :=
  walk_checked (widthBatch_iff.mp h)

#print axioms widthBatch_sound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
