import Uniform2752FinalPProductRankCertKCornersData2
import Uniform2752FinalPProductRankCertKGroups
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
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
