import Uniform2752FinalPProductRankCertKCornersData2
import Uniform2752FinalPProductRankCertKGroups

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart), on the light core: the shared mask groups of the shape-2 corner
pieces for slices `m ≥ 1`. `CG_2_x_j` is `withGroups 2 1 CK_2_x_j`, made a literal by `eval%`,
and `cgK_2_x_j` checks it in the kernel (through `maskGroupsB`). Used by the fold modules of every
slice `2_m`, `m ≥ 1` (with `withGroups_pos`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 0


def PCG_2_0_0 : List (Corner × List (Int × SlotData)) := withGroupsB 2 1 PCK_2_0_0
noncomputable def CG_2_0_0 : List (Corner × List (Int × SlotData)) := eval% PCG_2_0_0
theorem cgK_2_0_0 : withGroups 2 1 CK_2_0_0 = CG_2_0_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_2_1_0 : List (Corner × List (Int × SlotData)) := withGroupsB 2 1 PCK_2_1_0
noncomputable def CG_2_1_0 : List (Corner × List (Int × SlotData)) := eval% PCG_2_1_0
theorem cgK_2_1_0 : withGroups 2 1 CK_2_1_0 = CG_2_1_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_2_2_0 : List (Corner × List (Int × SlotData)) := withGroupsB 2 1 PCK_2_2_0
noncomputable def CG_2_2_0 : List (Corner × List (Int × SlotData)) := eval% PCG_2_2_0
theorem cgK_2_2_0 : withGroups 2 1 CK_2_2_0 = CG_2_2_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_2_3_0 : List (Corner × List (Int × SlotData)) := withGroupsB 2 1 PCK_2_3_0
noncomputable def CG_2_3_0 : List (Corner × List (Int × SlotData)) := eval% PCG_2_3_0
theorem cgK_2_3_0 : withGroups 2 1 CK_2_3_0 = CG_2_3_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_2_4_0 : List (Corner × List (Int × SlotData)) := withGroupsB 2 1 PCK_2_4_0
noncomputable def CG_2_4_0 : List (Corner × List (Int × SlotData)) := eval% PCG_2_4_0
theorem cgK_2_4_0 : withGroups 2 1 CK_2_4_0 = CG_2_4_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_2_5_0 : List (Corner × List (Int × SlotData)) := withGroupsB 2 1 PCK_2_5_0
noncomputable def CG_2_5_0 : List (Corner × List (Int × SlotData)) := eval% PCG_2_5_0
theorem cgK_2_5_0 : withGroups 2 1 CK_2_5_0 = CG_2_5_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_2_6_0 : List (Corner × List (Int × SlotData)) := withGroupsB 2 1 PCK_2_6_0
noncomputable def CG_2_6_0 : List (Corner × List (Int × SlotData)) := eval% PCG_2_6_0
theorem cgK_2_6_0 : withGroups 2 1 CK_2_6_0 = CG_2_6_0 := by
  rw [withGroups_eq_B]
  decide +kernel

def PCG_2_7_0 : List (Corner × List (Int × SlotData)) := withGroupsB 2 1 PCK_2_7_0
noncomputable def CG_2_7_0 : List (Corner × List (Int × SlotData)) := eval% PCG_2_7_0
theorem cgK_2_7_0 : withGroups 2 1 CK_2_7_0 = CG_2_7_0 := by
  rw [withGroups_eq_B]
  decide +kernel

end Uniform2754.ChainDetailed.Product.RankCert
