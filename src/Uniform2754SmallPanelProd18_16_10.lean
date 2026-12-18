import Uniform2754SmallPanelEndTable18
import Uniform2754SmallPanelFinalBand
namespace Uniform2754.Small.Panel.Book.P18_16_10
open ChainCompact ChainCompact.Full EndFast
set_option maxHeartbeats 180000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 240000
set_option Elab.async false
set_option profiler true
theorem x0_0 : finalBand T18.cached 18 0 0 = true := by decide +kernel
theorem x0_1 : finalBand T18.cached 18 0 1 = true := by decide +kernel
theorem x0_2 : finalBand T18.cached 18 0 2 = true := by decide +kernel
theorem x0_3 : finalBand T18.cached 18 0 3 = true := by decide +kernel
theorem x0_4 : finalBand T18.cached 18 0 4 = true := by decide +kernel
theorem x0_5 : finalBand T18.cached 18 0 5 = true := by decide +kernel
theorem x0_6 : finalBand T18.cached 18 0 6 = true := by decide +kernel
theorem x0_7 : finalBand T18.cached 18 0 7 = true := by decide +kernel
theorem x0_8 : finalBand T18.cached 18 0 8 = true := by decide +kernel
theorem x0_9 : finalBand T18.cached 18 0 9 = true := by decide +kernel
theorem k0 : sectionAt 18 16 10 0 = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  change x < 10 at h
  interval_cases x
  · exact (finalBand_eq T18.cached 18 0 0).symm.trans x0_0
  · exact (finalBand_eq T18.cached 18 0 1).symm.trans x0_1
  · exact (finalBand_eq T18.cached 18 0 2).symm.trans x0_2
  · exact (finalBand_eq T18.cached 18 0 3).symm.trans x0_3
  · exact (finalBand_eq T18.cached 18 0 4).symm.trans x0_4
  · exact (finalBand_eq T18.cached 18 0 5).symm.trans x0_5
  · exact (finalBand_eq T18.cached 18 0 6).symm.trans x0_6
  · exact (finalBand_eq T18.cached 18 0 7).symm.trans x0_7
  · exact (finalBand_eq T18.cached 18 0 8).symm.trans x0_8
  · exact (finalBand_eq T18.cached 18 0 9).symm.trans x0_9
theorem x1_0 : finalBand T18.cached 18 1 0 = true := by decide +kernel
theorem x1_1 : finalBand T18.cached 18 1 1 = true := by decide +kernel
theorem x1_2 : finalBand T18.cached 18 1 2 = true := by decide +kernel
theorem x1_3 : finalBand T18.cached 18 1 3 = true := by decide +kernel
theorem x1_4 : finalBand T18.cached 18 1 4 = true := by decide +kernel
theorem x1_5 : finalBand T18.cached 18 1 5 = true := by decide +kernel
theorem x1_6 : finalBand T18.cached 18 1 6 = true := by decide +kernel
theorem x1_7 : finalBand T18.cached 18 1 7 = true := by decide +kernel
theorem x1_8 : finalBand T18.cached 18 1 8 = true := by decide +kernel
theorem k1 : sectionAt 18 16 10 1 = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  change x < 9 at h
  interval_cases x
  · exact (finalBand_eq T18.cached 18 1 0).symm.trans x1_0
  · exact (finalBand_eq T18.cached 18 1 1).symm.trans x1_1
  · exact (finalBand_eq T18.cached 18 1 2).symm.trans x1_2
  · exact (finalBand_eq T18.cached 18 1 3).symm.trans x1_3
  · exact (finalBand_eq T18.cached 18 1 4).symm.trans x1_4
  · exact (finalBand_eq T18.cached 18 1 5).symm.trans x1_5
  · exact (finalBand_eq T18.cached 18 1 6).symm.trans x1_6
  · exact (finalBand_eq T18.cached 18 1 7).symm.trans x1_7
  · exact (finalBand_eq T18.cached 18 1 8).symm.trans x1_8
theorem x2_0 : finalBand T18.cached 18 2 0 = true := by decide +kernel
theorem x2_1 : finalBand T18.cached 18 2 1 = true := by decide +kernel
theorem x2_2 : finalBand T18.cached 18 2 2 = true := by decide +kernel
theorem x2_3 : finalBand T18.cached 18 2 3 = true := by decide +kernel
theorem x2_4 : finalBand T18.cached 18 2 4 = true := by decide +kernel
theorem x2_5 : finalBand T18.cached 18 2 5 = true := by decide +kernel
theorem x2_6 : finalBand T18.cached 18 2 6 = true := by decide +kernel
theorem x2_7 : finalBand T18.cached 18 2 7 = true := by decide +kernel
theorem k2 : sectionAt 18 16 10 2 = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  change x < 8 at h
  interval_cases x
  · exact (finalBand_eq T18.cached 18 2 0).symm.trans x2_0
  · exact (finalBand_eq T18.cached 18 2 1).symm.trans x2_1
  · exact (finalBand_eq T18.cached 18 2 2).symm.trans x2_2
  · exact (finalBand_eq T18.cached 18 2 3).symm.trans x2_3
  · exact (finalBand_eq T18.cached 18 2 4).symm.trans x2_4
  · exact (finalBand_eq T18.cached 18 2 5).symm.trans x2_5
  · exact (finalBand_eq T18.cached 18 2 6).symm.trans x2_6
  · exact (finalBand_eq T18.cached 18 2 7).symm.trans x2_7
theorem x3_0 : finalBand T18.cached 18 3 0 = true := by decide +kernel
theorem x3_1 : finalBand T18.cached 18 3 1 = true := by decide +kernel
theorem x3_2 : finalBand T18.cached 18 3 2 = true := by decide +kernel
theorem x3_3 : finalBand T18.cached 18 3 3 = true := by decide +kernel
theorem x3_4 : finalBand T18.cached 18 3 4 = true := by decide +kernel
theorem x3_5 : finalBand T18.cached 18 3 5 = true := by decide +kernel
theorem x3_6 : finalBand T18.cached 18 3 6 = true := by decide +kernel
theorem k3 : sectionAt 18 16 10 3 = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  change x < 7 at h
  interval_cases x
  · exact (finalBand_eq T18.cached 18 3 0).symm.trans x3_0
  · exact (finalBand_eq T18.cached 18 3 1).symm.trans x3_1
  · exact (finalBand_eq T18.cached 18 3 2).symm.trans x3_2
  · exact (finalBand_eq T18.cached 18 3 3).symm.trans x3_3
  · exact (finalBand_eq T18.cached 18 3 4).symm.trans x3_4
  · exact (finalBand_eq T18.cached 18 3 5).symm.trans x3_5
  · exact (finalBand_eq T18.cached 18 3 6).symm.trans x3_6
theorem x4_0 : finalBand T18.cached 18 4 0 = true := by decide +kernel
theorem x4_1 : finalBand T18.cached 18 4 1 = true := by decide +kernel
theorem x4_2 : finalBand T18.cached 18 4 2 = true := by decide +kernel
theorem x4_3 : finalBand T18.cached 18 4 3 = true := by decide +kernel
theorem x4_4 : finalBand T18.cached 18 4 4 = true := by decide +kernel
theorem x4_5 : finalBand T18.cached 18 4 5 = true := by decide +kernel
theorem k4 : sectionAt 18 16 10 4 = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  change x < 6 at h
  interval_cases x
  · exact (finalBand_eq T18.cached 18 4 0).symm.trans x4_0
  · exact (finalBand_eq T18.cached 18 4 1).symm.trans x4_1
  · exact (finalBand_eq T18.cached 18 4 2).symm.trans x4_2
  · exact (finalBand_eq T18.cached 18 4 3).symm.trans x4_3
  · exact (finalBand_eq T18.cached 18 4 4).symm.trans x4_4
  · exact (finalBand_eq T18.cached 18 4 5).symm.trans x4_5
theorem x5_0 : finalBand T18.cached 18 5 0 = true := by decide +kernel
theorem x5_1 : finalBand T18.cached 18 5 1 = true := by decide +kernel
theorem x5_2 : finalBand T18.cached 18 5 2 = true := by decide +kernel
theorem x5_3 : finalBand T18.cached 18 5 3 = true := by decide +kernel
theorem x5_4 : finalBand T18.cached 18 5 4 = true := by decide +kernel
theorem k5 : sectionAt 18 16 10 5 = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  change x < 5 at h
  interval_cases x
  · exact (finalBand_eq T18.cached 18 5 0).symm.trans x5_0
  · exact (finalBand_eq T18.cached 18 5 1).symm.trans x5_1
  · exact (finalBand_eq T18.cached 18 5 2).symm.trans x5_2
  · exact (finalBand_eq T18.cached 18 5 3).symm.trans x5_3
  · exact (finalBand_eq T18.cached 18 5 4).symm.trans x5_4
theorem x6_0 : finalBand T18.cached 18 6 0 = true := by decide +kernel
theorem x6_1 : finalBand T18.cached 18 6 1 = true := by decide +kernel
theorem x6_2 : finalBand T18.cached 18 6 2 = true := by decide +kernel
theorem x6_3 : finalBand T18.cached 18 6 3 = true := by decide +kernel
theorem k6 : sectionAt 18 16 10 6 = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  change x < 4 at h
  interval_cases x
  · exact (finalBand_eq T18.cached 18 6 0).symm.trans x6_0
  · exact (finalBand_eq T18.cached 18 6 1).symm.trans x6_1
  · exact (finalBand_eq T18.cached 18 6 2).symm.trans x6_2
  · exact (finalBand_eq T18.cached 18 6 3).symm.trans x6_3
theorem x7_0 : finalBand T18.cached 18 7 0 = true := by decide +kernel
theorem x7_1 : finalBand T18.cached 18 7 1 = true := by decide +kernel
theorem x7_2 : finalBand T18.cached 18 7 2 = true := by decide +kernel
theorem k7 : sectionAt 18 16 10 7 = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  change x < 3 at h
  interval_cases x
  · exact (finalBand_eq T18.cached 18 7 0).symm.trans x7_0
  · exact (finalBand_eq T18.cached 18 7 1).symm.trans x7_1
  · exact (finalBand_eq T18.cached 18 7 2).symm.trans x7_2
theorem x8_0 : finalBand T18.cached 18 8 0 = true := by decide +kernel
theorem x8_1 : finalBand T18.cached 18 8 1 = true := by decide +kernel
theorem k8 : sectionAt 18 16 10 8 = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  change x < 2 at h
  interval_cases x
  · exact (finalBand_eq T18.cached 18 8 0).symm.trans x8_0
  · exact (finalBand_eq T18.cached 18 8 1).symm.trans x8_1
theorem paidPage : page 18 16 10 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro k hk
  have h := List.mem_range.mp hk
  change k < 9 at h
  interval_cases k
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5
  · exact k6
  · exact k7
  · exact k8
#print axioms paidPage
end Uniform2754.Small.Panel.Book.P18_16_10
