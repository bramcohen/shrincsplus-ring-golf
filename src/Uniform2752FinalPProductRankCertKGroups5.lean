import Uniform2752FinalPProductRankCertKCornersData5
import Uniform2752FinalPProductRankCertKGroups

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart), on the light core: the shared mask groups of the shape-5 corner
pieces for slices `m ≥ 1`. `CG_5_x_j` is `withGroups 5 1 CK_5_x_j`, made a literal by `eval%`,
and `cgK_5_x_j` checks it in the kernel (through `maskGroupsB`). Used by the fold modules of every
slice `5_m`, `m ≥ 1` (with `withGroups_pos`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 0


def PCG_5_0_0 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_0_0
noncomputable def CG_5_0_0 : List (Corner × List (Int × SlotData)) := eval% PCG_5_0_0
theorem cgK_5_0_0 : withGroups 5 1 CK_5_0_0 = CG_5_0_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_0_1 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_0_1
noncomputable def CG_5_0_1 : List (Corner × List (Int × SlotData)) := eval% PCG_5_0_1
theorem cgK_5_0_1 : withGroups 5 1 CK_5_0_1 = CG_5_0_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_1_0 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_1_0
noncomputable def CG_5_1_0 : List (Corner × List (Int × SlotData)) := eval% PCG_5_1_0
theorem cgK_5_1_0 : withGroups 5 1 CK_5_1_0 = CG_5_1_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_1_1 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_1_1
noncomputable def CG_5_1_1 : List (Corner × List (Int × SlotData)) := eval% PCG_5_1_1
theorem cgK_5_1_1 : withGroups 5 1 CK_5_1_1 = CG_5_1_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_1_2 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_1_2
noncomputable def CG_5_1_2 : List (Corner × List (Int × SlotData)) := eval% PCG_5_1_2
theorem cgK_5_1_2 : withGroups 5 1 CK_5_1_2 = CG_5_1_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_2_0 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_2_0
noncomputable def CG_5_2_0 : List (Corner × List (Int × SlotData)) := eval% PCG_5_2_0
theorem cgK_5_2_0 : withGroups 5 1 CK_5_2_0 = CG_5_2_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_2_1 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_2_1
noncomputable def CG_5_2_1 : List (Corner × List (Int × SlotData)) := eval% PCG_5_2_1
theorem cgK_5_2_1 : withGroups 5 1 CK_5_2_1 = CG_5_2_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_2_2 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_2_2
noncomputable def CG_5_2_2 : List (Corner × List (Int × SlotData)) := eval% PCG_5_2_2
theorem cgK_5_2_2 : withGroups 5 1 CK_5_2_2 = CG_5_2_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_3_0 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_3_0
noncomputable def CG_5_3_0 : List (Corner × List (Int × SlotData)) := eval% PCG_5_3_0
theorem cgK_5_3_0 : withGroups 5 1 CK_5_3_0 = CG_5_3_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_3_1 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_3_1
noncomputable def CG_5_3_1 : List (Corner × List (Int × SlotData)) := eval% PCG_5_3_1
theorem cgK_5_3_1 : withGroups 5 1 CK_5_3_1 = CG_5_3_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_3_2 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_3_2
noncomputable def CG_5_3_2 : List (Corner × List (Int × SlotData)) := eval% PCG_5_3_2
theorem cgK_5_3_2 : withGroups 5 1 CK_5_3_2 = CG_5_3_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_4_0 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_4_0
noncomputable def CG_5_4_0 : List (Corner × List (Int × SlotData)) := eval% PCG_5_4_0
theorem cgK_5_4_0 : withGroups 5 1 CK_5_4_0 = CG_5_4_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_4_1 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_4_1
noncomputable def CG_5_4_1 : List (Corner × List (Int × SlotData)) := eval% PCG_5_4_1
theorem cgK_5_4_1 : withGroups 5 1 CK_5_4_1 = CG_5_4_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_4_2 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_4_2
noncomputable def CG_5_4_2 : List (Corner × List (Int × SlotData)) := eval% PCG_5_4_2
theorem cgK_5_4_2 : withGroups 5 1 CK_5_4_2 = CG_5_4_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_5_0 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_5_0
noncomputable def CG_5_5_0 : List (Corner × List (Int × SlotData)) := eval% PCG_5_5_0
theorem cgK_5_5_0 : withGroups 5 1 CK_5_5_0 = CG_5_5_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_5_1 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_5_1
noncomputable def CG_5_5_1 : List (Corner × List (Int × SlotData)) := eval% PCG_5_5_1
theorem cgK_5_5_1 : withGroups 5 1 CK_5_5_1 = CG_5_5_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_5_2 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_5_2
noncomputable def CG_5_5_2 : List (Corner × List (Int × SlotData)) := eval% PCG_5_5_2
theorem cgK_5_5_2 : withGroups 5 1 CK_5_5_2 = CG_5_5_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_5_3 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_5_3
noncomputable def CG_5_5_3 : List (Corner × List (Int × SlotData)) := eval% PCG_5_5_3
theorem cgK_5_5_3 : withGroups 5 1 CK_5_5_3 = CG_5_5_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_6_0 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_6_0
noncomputable def CG_5_6_0 : List (Corner × List (Int × SlotData)) := eval% PCG_5_6_0
theorem cgK_5_6_0 : withGroups 5 1 CK_5_6_0 = CG_5_6_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_6_1 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_6_1
noncomputable def CG_5_6_1 : List (Corner × List (Int × SlotData)) := eval% PCG_5_6_1
theorem cgK_5_6_1 : withGroups 5 1 CK_5_6_1 = CG_5_6_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_6_2 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_6_2
noncomputable def CG_5_6_2 : List (Corner × List (Int × SlotData)) := eval% PCG_5_6_2
theorem cgK_5_6_2 : withGroups 5 1 CK_5_6_2 = CG_5_6_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_6_3 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_6_3
noncomputable def CG_5_6_3 : List (Corner × List (Int × SlotData)) := eval% PCG_5_6_3
theorem cgK_5_6_3 : withGroups 5 1 CK_5_6_3 = CG_5_6_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_7_0 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_7_0
noncomputable def CG_5_7_0 : List (Corner × List (Int × SlotData)) := eval% PCG_5_7_0
theorem cgK_5_7_0 : withGroups 5 1 CK_5_7_0 = CG_5_7_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_7_1 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_7_1
noncomputable def CG_5_7_1 : List (Corner × List (Int × SlotData)) := eval% PCG_5_7_1
theorem cgK_5_7_1 : withGroups 5 1 CK_5_7_1 = CG_5_7_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_7_2 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_7_2
noncomputable def CG_5_7_2 : List (Corner × List (Int × SlotData)) := eval% PCG_5_7_2
theorem cgK_5_7_2 : withGroups 5 1 CK_5_7_2 = CG_5_7_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_7_3 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_7_3
noncomputable def CG_5_7_3 : List (Corner × List (Int × SlotData)) := eval% PCG_5_7_3
theorem cgK_5_7_3 : withGroups 5 1 CK_5_7_3 = CG_5_7_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_8_0 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_8_0
noncomputable def CG_5_8_0 : List (Corner × List (Int × SlotData)) := eval% PCG_5_8_0
theorem cgK_5_8_0 : withGroups 5 1 CK_5_8_0 = CG_5_8_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_8_1 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_8_1
noncomputable def CG_5_8_1 : List (Corner × List (Int × SlotData)) := eval% PCG_5_8_1
theorem cgK_5_8_1 : withGroups 5 1 CK_5_8_1 = CG_5_8_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_8_2 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_8_2
noncomputable def CG_5_8_2 : List (Corner × List (Int × SlotData)) := eval% PCG_5_8_2
theorem cgK_5_8_2 : withGroups 5 1 CK_5_8_2 = CG_5_8_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_5_8_3 : List (Corner × List (Int × SlotData)) := withGroupsB 5 1 PCK_5_8_3
noncomputable def CG_5_8_3 : List (Corner × List (Int × SlotData)) := eval% PCG_5_8_3
theorem cgK_5_8_3 : withGroups 5 1 CK_5_8_3 = CG_5_8_3 := by
  rw [withGroups_eq_B]
  decide +kernel

end Uniform2754.ChainDetailed.Product.RankCert
