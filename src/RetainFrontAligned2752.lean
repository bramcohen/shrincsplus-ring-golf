import RetainFrontTransfer2752
import RetainFrontBands2752
import RetainFrontProgram2752
import RetainCookBands2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.RearGeometry2752
open RetainFrontFields2752 (firstList earlyList)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000

theorem earlyAligned (q : ℕ) (big : Bool) (d i : Fin 4) :
    Aligned (basket 8 (catalogue i 8) ((program q d).early i) (earlyOp q big))
      (fun v => earlyI q big (Draws.supportedAt 8 (catalogue i 8) v))
      (RetainFrontFields2752.mode q big) (Draws.ceiling 8 (catalogue i 8)) (earlyList q i.val) := by
  have h : (earlyList q i.val).map WarmDemand2752.Level.v =
      (RetainRearFields2752.levels q 0 i.val 8).map WarmDemand2752.Level.v := by
    rw [earlyList, RetainRearFields2752.levels, List.map_map, List.map_map]
    rfl
  apply aligned 8 q (4+i.val)
  · rw [h]; exact levels_order q 0 i.val 8 le_rfl
  · rw [h]; exact levels_mem q 0 i 8 le_rfl
  · intro f hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    simp only [RetainFrontFields2752.early, RetainFrontFields2752.plain]
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    exact early_push q big i j (List.mem_range.mp hj)

theorem firstAligned (q : ℕ) (big : Bool) (d : Fin 4) (far : Bool) :
    Aligned (stamps (program q d).first (stampOp q big d far))
      (fun v => push (advanceCost q big (firstMenu d far v)))
      (RetainFrontFields2752.mode q big) 254 (firstList q d.val far) := by
  have h : (firstList q d.val far).map WarmDemand2752.Level.v = [254,126,62,30,14,6,2] := by
    rw [firstList, List.map_map]
    rfl
  rw [show 254 = lower 255 by decide +kernel]
  apply stampSuffix q d.val _ _ _ _ 255
  · rw [h]; decide +kernel
  · rw [h]
    intro v
    simp [Reentry.Partial.Flex.Wide.History2754.levels]
    constructor
    · intro hv
      rcases hv with h|h|h|h|h|h|h <;> subst v <;> decide
    · rintro ⟨hv,hp,hu⟩
      rcases hv with h|h|h|h|h|h|h|h <;> subst v <;> first | decide | omega
  · intro f hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    simp only [RetainFrontFields2752.first, RetainFrontFields2752.plain]
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    change j ∈ ([1,2,3,4,5,6,7] : List ℕ) at hj
    simp at hj
    have bounds : 0 < j ∧ j < 8 := by
      rcases hj with h|h|h|h|h|h|h <;> subst j <;> decide
    have hu : j < 8 := by omega
    have e : RetainRearFields2752.credit 8 j = key j := by
      rw [credit_band 8 j le_rfl hu, RearGeometry2752.band, show key 8 = 0 by rfl, Nat.sub_zero]
    change push (advanceCost q big (firstMenu d far (RetainRearFields2752.credit 8 j))) = _
    rw [e]
    exact first_push q big d j bounds.1 hu far

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
