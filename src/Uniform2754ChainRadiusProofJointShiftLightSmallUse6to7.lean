import Uniform2754ChainRadiusProofJointShiftLightTop
import Uniform2754ChainRadiusProofJointShiftLightSmall6
import Uniform2754ChainRadiusProofJointShiftLightSmall7
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open WarmCore.Intake.Light.RadiusSmall
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
noncomputable section
def settings6 : Thresholds := fun i _ => ![(1,883860568329288787424308),(1,3490304476107419736957059),(1,120237685562385002605649155)] i
theorem accepts6 : Check grid settings6 5 := by
  intro _ i
  fin_cases i
  · exact testU16Q6
  · exact testU32Q6
  · exact testU64Q6
theorem rowsU16Q6 (j : Fin 6) : HasLight setupU16Q6 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU16Q6 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem rowsU32Q6 (j : Fin 6) : HasLight setupU32Q6 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU32Q6 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem rowsU64Q6 (j : Fin 6) : HasLight setupU64Q6 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU64Q6 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem source6 : ready grid settings6 5 := by
  intro i j
  fin_cases i
  · exact rowsU16Q6 j
  · exact rowsU32Q6 j
  · exact rowsU64Q6 j
theorem flight6 : measured 5 ≤ ∑ p ∈ Finset.range 8, flightStage grid settings6 5 p :=
  flightUpper grid validated _ _ accepts6 source6
def settings7 : Thresholds := fun i _ => ![(1,619144397053084145754763),(1,2221334299415852079228124),(1,75783512735982282178886361)] i
theorem accepts7 : Check grid settings7 6 := by
  intro _ i
  fin_cases i
  · exact testU16Q7
  · exact testU32Q7
  · exact testU64Q7
theorem rowsU16Q7 (j : Fin 6) : HasLight setupU16Q7 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU16Q7 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem rowsU32Q7 (j : Fin 6) : HasLight setupU32Q7 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU32Q7 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem rowsU64Q7 (j : Fin 6) : HasLight setupU64Q7 j.val := by
  unfold HasLight warmSource
  apply columnStored
  intro k hk
  exact List.all_eq_true.mp (List.all_eq_true.mp massU64Q7 j.val (List.mem_range.mpr j.isLt)) k
    (List.mem_range.mpr (Nat.lt_succ_of_le hk))
theorem source7 : ready grid settings7 6 := by
  intro i j
  fin_cases i
  · exact rowsU16Q7 j
  · exact rowsU32Q7 j
  · exact rowsU64Q7 j
theorem flight7 : measured 6 ≤ ∑ p ∈ Finset.range 8, flightStage grid settings7 6 p :=
  flightUpper grid validated _ _ accepts7 source7
#print axioms flight7
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse

