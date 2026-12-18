import Uniform2754ChainRadiusProofJointShiftLightTop
import Uniform2754ChainRadiusProofJointShiftLightSmall3
import Uniform2754ChainRadiusProofJointShiftLightSmall4
import Uniform2754ChainRadiusProofJointShiftLightSmall5
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open WarmCore.Intake.Light.RadiusSmall
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
noncomputable section
def settings3 : Thresholds := fun i _ => ![(1,1),(1,1),(1,1)] i
theorem accepts3 : Check grid settings3 2 := by
  intro _ i
  fin_cases i
  · exact testU16Q3
  · exact testU32Q3
  · exact testU64Q3
theorem rowsU16Q3 (j : Fin 6) : HasLight setupU16Q3 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU16Q3 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem rowsU32Q3 (j : Fin 6) : HasLight setupU32Q3 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU32Q3 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem rowsU64Q3 (j : Fin 6) : HasLight setupU64Q3 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU64Q3 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem source3 : ready grid settings3 2 := by
  intro i j
  fin_cases i
  · exact rowsU16Q3 j
  · exact rowsU32Q3 j
  · exact rowsU64Q3 j
theorem flight3 : measured 2 ≤ ∑ p ∈ Finset.range 8, flightStage grid settings3 2 p :=
  flightUpper grid validated _ _ accepts3 source3
def settings4 : Thresholds := fun i _ => ![(1,1),(1,1),(1,1)] i
theorem accepts4 : Check grid settings4 3 := by
  intro _ i
  fin_cases i
  · exact testU16Q4
  · exact testU32Q4
  · exact testU64Q4
theorem rowsU16Q4 (j : Fin 6) : HasLight setupU16Q4 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU16Q4 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem rowsU32Q4 (j : Fin 6) : HasLight setupU32Q4 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU32Q4 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem rowsU64Q4 (j : Fin 6) : HasLight setupU64Q4 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU64Q4 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem source4 : ready grid settings4 3 := by
  intro i j
  fin_cases i
  · exact rowsU16Q4 j
  · exact rowsU32Q4 j
  · exact rowsU64Q4 j
theorem flight4 : measured 3 ≤ ∑ p ∈ Finset.range 8, flightStage grid settings4 3 p :=
  flightUpper grid validated _ _ accepts4 source4
def settings5 : Thresholds := fun i _ => ![(1,1),(1,1),(1,1)] i
theorem accepts5 : Check grid settings5 4 := by
  intro _ i
  fin_cases i
  · exact testU16Q5
  · exact testU32Q5
  · exact testU64Q5
theorem rowsU16Q5 (j : Fin 6) : HasLight setupU16Q5 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU16Q5 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem rowsU32Q5 (j : Fin 6) : HasLight setupU32Q5 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU32Q5 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem rowsU64Q5 (j : Fin 6) : HasLight setupU64Q5 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU64Q5 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem source5 : ready grid settings5 4 := by
  intro i j
  fin_cases i
  · exact rowsU16Q5 j
  · exact rowsU32Q5 j
  · exact rowsU64Q5 j
theorem flight5 : measured 4 ≤ ∑ p ∈ Finset.range 8, flightStage grid settings5 4 p :=
  flightUpper grid validated _ _ accepts5 source5
#print axioms flight5
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse

