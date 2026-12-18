import Uniform2754ChainCompactFullDaily
import Uniform2754SmallPanelBook
namespace Uniform2754.Small.Panel.Book.P16_64_3
open ChainCompact ChainCompact.Full
set_option maxHeartbeats 160000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 240000
set_option profiler true
set_option Elab.async false
theorem x0_0 : Daily.stripe 16 64 3 0 0 = true := by decide +kernel
theorem x0_1 : Daily.stripe 16 64 3 0 1 = true := by decide +kernel
theorem x0_2 : Daily.stripe 16 64 3 0 2 = true := by decide +kernel
theorem x0_3 : Daily.stripe 16 64 3 0 3 = true := by decide +kernel
theorem x0_4 : Daily.stripe 16 64 3 0 4 = true := by decide +kernel
theorem x0_5 : Daily.stripe 16 64 3 0 5 = true := by decide +kernel
theorem x0_6 : Daily.stripe 16 64 3 0 6 = true := by decide +kernel
theorem x0_7 : Daily.stripe 16 64 3 0 7 = true := by decide +kernel
theorem x0_8 : Daily.stripe 16 64 3 0 8 = true := by decide +kernel
theorem x0_9 : Daily.stripe 16 64 3 0 9 = true := by decide +kernel
theorem k0 : Daily.line 16 64 3 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 10 at h
  interval_cases j
  · exact x0_0
  · exact x0_1
  · exact x0_2
  · exact x0_3
  · exact x0_4
  · exact x0_5
  · exact x0_6
  · exact x0_7
  · exact x0_8
  · exact x0_9
theorem x1_0 : Daily.stripe 16 64 3 1 0 = true := by decide +kernel
theorem x1_1 : Daily.stripe 16 64 3 1 1 = true := by decide +kernel
theorem x1_2 : Daily.stripe 16 64 3 1 2 = true := by decide +kernel
theorem x1_3 : Daily.stripe 16 64 3 1 3 = true := by decide +kernel
theorem x1_4 : Daily.stripe 16 64 3 1 4 = true := by decide +kernel
theorem x1_5 : Daily.stripe 16 64 3 1 5 = true := by decide +kernel
theorem x1_6 : Daily.stripe 16 64 3 1 6 = true := by decide +kernel
theorem x1_7 : Daily.stripe 16 64 3 1 7 = true := by decide +kernel
theorem x1_8 : Daily.stripe 16 64 3 1 8 = true := by decide +kernel
theorem k1 : Daily.line 16 64 3 1 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 9 at h
  interval_cases j
  · exact x1_0
  · exact x1_1
  · exact x1_2
  · exact x1_3
  · exact x1_4
  · exact x1_5
  · exact x1_6
  · exact x1_7
  · exact x1_8
theorem x2_0 : Daily.stripe 16 64 3 2 0 = true := by decide +kernel
theorem x2_1 : Daily.stripe 16 64 3 2 1 = true := by decide +kernel
theorem x2_2 : Daily.stripe 16 64 3 2 2 = true := by decide +kernel
theorem x2_3 : Daily.stripe 16 64 3 2 3 = true := by decide +kernel
theorem x2_4 : Daily.stripe 16 64 3 2 4 = true := by decide +kernel
theorem x2_5 : Daily.stripe 16 64 3 2 5 = true := by decide +kernel
theorem x2_6 : Daily.stripe 16 64 3 2 6 = true := by decide +kernel
theorem x2_7 : Daily.stripe 16 64 3 2 7 = true := by decide +kernel
theorem k2 : Daily.line 16 64 3 2 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 8 at h
  interval_cases j
  · exact x2_0
  · exact x2_1
  · exact x2_2
  · exact x2_3
  · exact x2_4
  · exact x2_5
  · exact x2_6
  · exact x2_7
theorem x3_0 : Daily.stripe 16 64 3 3 0 = true := by decide +kernel
theorem x3_1 : Daily.stripe 16 64 3 3 1 = true := by decide +kernel
theorem x3_2 : Daily.stripe 16 64 3 3 2 = true := by decide +kernel
theorem x3_3 : Daily.stripe 16 64 3 3 3 = true := by decide +kernel
theorem x3_4 : Daily.stripe 16 64 3 3 4 = true := by decide +kernel
theorem x3_5 : Daily.stripe 16 64 3 3 5 = true := by decide +kernel
theorem x3_6 : Daily.stripe 16 64 3 3 6 = true := by decide +kernel
theorem k3 : Daily.line 16 64 3 3 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact x3_0
  · exact x3_1
  · exact x3_2
  · exact x3_3
  · exact x3_4
  · exact x3_5
  · exact x3_6
theorem x4_0 : Daily.stripe 16 64 3 4 0 = true := by decide +kernel
theorem x4_1 : Daily.stripe 16 64 3 4 1 = true := by decide +kernel
theorem x4_2 : Daily.stripe 16 64 3 4 2 = true := by decide +kernel
theorem x4_3 : Daily.stripe 16 64 3 4 3 = true := by decide +kernel
theorem x4_4 : Daily.stripe 16 64 3 4 4 = true := by decide +kernel
theorem x4_5 : Daily.stripe 16 64 3 4 5 = true := by decide +kernel
theorem k4 : Daily.line 16 64 3 4 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 6 at h
  interval_cases j
  · exact x4_0
  · exact x4_1
  · exact x4_2
  · exact x4_3
  · exact x4_4
  · exact x4_5
theorem k5 : Daily.line 16 64 3 5 = true := by decide +kernel
theorem k6 : Daily.line 16 64 3 6 = true := by decide +kernel
theorem k7 : Daily.line 16 64 3 7 = true := by decide +kernel
theorem k8 : Daily.line 16 64 3 8 = true := by decide +kernel
theorem donePage : Daily.page 16 64 3 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 9 at h
  interval_cases j
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5
  · exact k6
  · exact k7
  · exact k8
theorem paidPage : page 16 64 3 = true :=
  (page_eq 16 64 3).trans ((Daily.pageEq 16 64 3).symm.trans donePage)
#print axioms paidPage
end Uniform2754.Small.Panel.Book.P16_64_3
