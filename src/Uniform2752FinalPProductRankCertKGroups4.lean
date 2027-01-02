import Uniform2752FinalPProductRankCertKCornersData4
import Uniform2752FinalPProductRankCertKGroups

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart), on the light core: the shared mask groups of the shape-4 corner
pieces for slices `m ≥ 1`. `CG_4_x_j` is `withGroups 4 1 CK_4_x_j`, made a literal by `eval%`,
and `cgK_4_x_j` checks it in the kernel (through `maskGroupsB`). Used by the fold modules of every
slice `4_m`, `m ≥ 1` (with `withGroups_pos`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 0


def PCG_4_0_0 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_0_0
noncomputable def CG_4_0_0 : List (Corner × List (Int × SlotData)) := eval% PCG_4_0_0
theorem cgK_4_0_0 : withGroups 4 1 CK_4_0_0 = CG_4_0_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_0_1 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_0_1
noncomputable def CG_4_0_1 : List (Corner × List (Int × SlotData)) := eval% PCG_4_0_1
theorem cgK_4_0_1 : withGroups 4 1 CK_4_0_1 = CG_4_0_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_0_2 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_0_2
noncomputable def CG_4_0_2 : List (Corner × List (Int × SlotData)) := eval% PCG_4_0_2
theorem cgK_4_0_2 : withGroups 4 1 CK_4_0_2 = CG_4_0_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_0_3 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_0_3
noncomputable def CG_4_0_3 : List (Corner × List (Int × SlotData)) := eval% PCG_4_0_3
theorem cgK_4_0_3 : withGroups 4 1 CK_4_0_3 = CG_4_0_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_1_0 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_1_0
noncomputable def CG_4_1_0 : List (Corner × List (Int × SlotData)) := eval% PCG_4_1_0
theorem cgK_4_1_0 : withGroups 4 1 CK_4_1_0 = CG_4_1_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_1_1 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_1_1
noncomputable def CG_4_1_1 : List (Corner × List (Int × SlotData)) := eval% PCG_4_1_1
theorem cgK_4_1_1 : withGroups 4 1 CK_4_1_1 = CG_4_1_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_1_2 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_1_2
noncomputable def CG_4_1_2 : List (Corner × List (Int × SlotData)) := eval% PCG_4_1_2
theorem cgK_4_1_2 : withGroups 4 1 CK_4_1_2 = CG_4_1_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_1_3 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_1_3
noncomputable def CG_4_1_3 : List (Corner × List (Int × SlotData)) := eval% PCG_4_1_3
theorem cgK_4_1_3 : withGroups 4 1 CK_4_1_3 = CG_4_1_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_2_0 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_2_0
noncomputable def CG_4_2_0 : List (Corner × List (Int × SlotData)) := eval% PCG_4_2_0
theorem cgK_4_2_0 : withGroups 4 1 CK_4_2_0 = CG_4_2_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_2_1 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_2_1
noncomputable def CG_4_2_1 : List (Corner × List (Int × SlotData)) := eval% PCG_4_2_1
theorem cgK_4_2_1 : withGroups 4 1 CK_4_2_1 = CG_4_2_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_2_2 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_2_2
noncomputable def CG_4_2_2 : List (Corner × List (Int × SlotData)) := eval% PCG_4_2_2
theorem cgK_4_2_2 : withGroups 4 1 CK_4_2_2 = CG_4_2_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_2_3 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_2_3
noncomputable def CG_4_2_3 : List (Corner × List (Int × SlotData)) := eval% PCG_4_2_3
theorem cgK_4_2_3 : withGroups 4 1 CK_4_2_3 = CG_4_2_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_3_0 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_3_0
noncomputable def CG_4_3_0 : List (Corner × List (Int × SlotData)) := eval% PCG_4_3_0
theorem cgK_4_3_0 : withGroups 4 1 CK_4_3_0 = CG_4_3_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_3_1 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_3_1
noncomputable def CG_4_3_1 : List (Corner × List (Int × SlotData)) := eval% PCG_4_3_1
theorem cgK_4_3_1 : withGroups 4 1 CK_4_3_1 = CG_4_3_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_3_2 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_3_2
noncomputable def CG_4_3_2 : List (Corner × List (Int × SlotData)) := eval% PCG_4_3_2
theorem cgK_4_3_2 : withGroups 4 1 CK_4_3_2 = CG_4_3_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_3_3 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_3_3
noncomputable def CG_4_3_3 : List (Corner × List (Int × SlotData)) := eval% PCG_4_3_3
theorem cgK_4_3_3 : withGroups 4 1 CK_4_3_3 = CG_4_3_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_3_4 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_3_4
noncomputable def CG_4_3_4 : List (Corner × List (Int × SlotData)) := eval% PCG_4_3_4
theorem cgK_4_3_4 : withGroups 4 1 CK_4_3_4 = CG_4_3_4 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_4_0 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_4_0
noncomputable def CG_4_4_0 : List (Corner × List (Int × SlotData)) := eval% PCG_4_4_0
theorem cgK_4_4_0 : withGroups 4 1 CK_4_4_0 = CG_4_4_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_4_1 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_4_1
noncomputable def CG_4_4_1 : List (Corner × List (Int × SlotData)) := eval% PCG_4_4_1
theorem cgK_4_4_1 : withGroups 4 1 CK_4_4_1 = CG_4_4_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_4_2 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_4_2
noncomputable def CG_4_4_2 : List (Corner × List (Int × SlotData)) := eval% PCG_4_4_2
theorem cgK_4_4_2 : withGroups 4 1 CK_4_4_2 = CG_4_4_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_4_3 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_4_3
noncomputable def CG_4_4_3 : List (Corner × List (Int × SlotData)) := eval% PCG_4_4_3
theorem cgK_4_4_3 : withGroups 4 1 CK_4_4_3 = CG_4_4_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_4_4 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_4_4
noncomputable def CG_4_4_4 : List (Corner × List (Int × SlotData)) := eval% PCG_4_4_4
theorem cgK_4_4_4 : withGroups 4 1 CK_4_4_4 = CG_4_4_4 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_5_0 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_5_0
noncomputable def CG_4_5_0 : List (Corner × List (Int × SlotData)) := eval% PCG_4_5_0
theorem cgK_4_5_0 : withGroups 4 1 CK_4_5_0 = CG_4_5_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_5_1 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_5_1
noncomputable def CG_4_5_1 : List (Corner × List (Int × SlotData)) := eval% PCG_4_5_1
theorem cgK_4_5_1 : withGroups 4 1 CK_4_5_1 = CG_4_5_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_5_2 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_5_2
noncomputable def CG_4_5_2 : List (Corner × List (Int × SlotData)) := eval% PCG_4_5_2
theorem cgK_4_5_2 : withGroups 4 1 CK_4_5_2 = CG_4_5_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_5_3 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_5_3
noncomputable def CG_4_5_3 : List (Corner × List (Int × SlotData)) := eval% PCG_4_5_3
theorem cgK_4_5_3 : withGroups 4 1 CK_4_5_3 = CG_4_5_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_5_4 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_5_4
noncomputable def CG_4_5_4 : List (Corner × List (Int × SlotData)) := eval% PCG_4_5_4
theorem cgK_4_5_4 : withGroups 4 1 CK_4_5_4 = CG_4_5_4 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_6_0 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_6_0
noncomputable def CG_4_6_0 : List (Corner × List (Int × SlotData)) := eval% PCG_4_6_0
theorem cgK_4_6_0 : withGroups 4 1 CK_4_6_0 = CG_4_6_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_6_1 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_6_1
noncomputable def CG_4_6_1 : List (Corner × List (Int × SlotData)) := eval% PCG_4_6_1
theorem cgK_4_6_1 : withGroups 4 1 CK_4_6_1 = CG_4_6_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_6_2 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_6_2
noncomputable def CG_4_6_2 : List (Corner × List (Int × SlotData)) := eval% PCG_4_6_2
theorem cgK_4_6_2 : withGroups 4 1 CK_4_6_2 = CG_4_6_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_6_3 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_6_3
noncomputable def CG_4_6_3 : List (Corner × List (Int × SlotData)) := eval% PCG_4_6_3
theorem cgK_4_6_3 : withGroups 4 1 CK_4_6_3 = CG_4_6_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_6_4 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_6_4
noncomputable def CG_4_6_4 : List (Corner × List (Int × SlotData)) := eval% PCG_4_6_4
theorem cgK_4_6_4 : withGroups 4 1 CK_4_6_4 = CG_4_6_4 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_7_0 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_7_0
noncomputable def CG_4_7_0 : List (Corner × List (Int × SlotData)) := eval% PCG_4_7_0
theorem cgK_4_7_0 : withGroups 4 1 CK_4_7_0 = CG_4_7_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_7_1 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_7_1
noncomputable def CG_4_7_1 : List (Corner × List (Int × SlotData)) := eval% PCG_4_7_1
theorem cgK_4_7_1 : withGroups 4 1 CK_4_7_1 = CG_4_7_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_7_2 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_7_2
noncomputable def CG_4_7_2 : List (Corner × List (Int × SlotData)) := eval% PCG_4_7_2
theorem cgK_4_7_2 : withGroups 4 1 CK_4_7_2 = CG_4_7_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_7_3 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_7_3
noncomputable def CG_4_7_3 : List (Corner × List (Int × SlotData)) := eval% PCG_4_7_3
theorem cgK_4_7_3 : withGroups 4 1 CK_4_7_3 = CG_4_7_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_7_4 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_7_4
noncomputable def CG_4_7_4 : List (Corner × List (Int × SlotData)) := eval% PCG_4_7_4
theorem cgK_4_7_4 : withGroups 4 1 CK_4_7_4 = CG_4_7_4 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_8_0 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_8_0
noncomputable def CG_4_8_0 : List (Corner × List (Int × SlotData)) := eval% PCG_4_8_0
theorem cgK_4_8_0 : withGroups 4 1 CK_4_8_0 = CG_4_8_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_8_1 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_8_1
noncomputable def CG_4_8_1 : List (Corner × List (Int × SlotData)) := eval% PCG_4_8_1
theorem cgK_4_8_1 : withGroups 4 1 CK_4_8_1 = CG_4_8_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_8_2 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_8_2
noncomputable def CG_4_8_2 : List (Corner × List (Int × SlotData)) := eval% PCG_4_8_2
theorem cgK_4_8_2 : withGroups 4 1 CK_4_8_2 = CG_4_8_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_8_3 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_8_3
noncomputable def CG_4_8_3 : List (Corner × List (Int × SlotData)) := eval% PCG_4_8_3
theorem cgK_4_8_3 : withGroups 4 1 CK_4_8_3 = CG_4_8_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_9_0 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_9_0
noncomputable def CG_4_9_0 : List (Corner × List (Int × SlotData)) := eval% PCG_4_9_0
theorem cgK_4_9_0 : withGroups 4 1 CK_4_9_0 = CG_4_9_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_9_1 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_9_1
noncomputable def CG_4_9_1 : List (Corner × List (Int × SlotData)) := eval% PCG_4_9_1
theorem cgK_4_9_1 : withGroups 4 1 CK_4_9_1 = CG_4_9_1 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_9_2 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_9_2
noncomputable def CG_4_9_2 : List (Corner × List (Int × SlotData)) := eval% PCG_4_9_2
theorem cgK_4_9_2 : withGroups 4 1 CK_4_9_2 = CG_4_9_2 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_9_3 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_9_3
noncomputable def CG_4_9_3 : List (Corner × List (Int × SlotData)) := eval% PCG_4_9_3
theorem cgK_4_9_3 : withGroups 4 1 CK_4_9_3 = CG_4_9_3 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_4_9_4 : List (Corner × List (Int × SlotData)) := withGroupsB 4 1 PCK_4_9_4
noncomputable def CG_4_9_4 : List (Corner × List (Int × SlotData)) := eval% PCG_4_9_4
theorem cgK_4_9_4 : withGroups 4 1 CK_4_9_4 = CG_4_9_4 := by
  rw [withGroups_eq_B]
  decide +kernel

end Uniform2754.ChainDetailed.Product.RankCert
