import Uniform2754SmallPanelBook
namespace Uniform2754.Small.Panel.Book
open ChainCompact.Full
set_option maxHeartbeats 120000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 240000
set_option profiler true
theorem p4_16_0 : page 4 16 0 = true := by decide +kernel
theorem p4_16_1 : page 4 16 1 = true := by decide +kernel
theorem p4_16_2 : page 4 16 2 = true := by decide +kernel
theorem p4_16_3 : page 4 16 3 = true := by decide +kernel
theorem p4_16_4 : page 4 16 4 = true := by decide +kernel
theorem p4_16_5 : page 4 16 5 = true := by decide +kernel
theorem p4_16_6 : page 4 16 6 = true := by decide +kernel
theorem p4_16_7 : page 4 16 7 = true := by decide +kernel
theorem p4_16_8 : page 4 16 8 = true := by decide +kernel
theorem p4_16_9 : page 4 16 9 = true := by decide +kernel
theorem p4_16_10 : page 4 16 10 = true := by decide +kernel
theorem p4_32_0 : page 4 32 0 = true := by decide +kernel
theorem p4_32_1 : page 4 32 1 = true := by decide +kernel
theorem p4_32_2 : page 4 32 2 = true := by decide +kernel
theorem p4_32_3 : page 4 32 3 = true := by decide +kernel
theorem p4_32_4 : page 4 32 4 = true := by decide +kernel
theorem p4_64_0 : page 4 64 0 = true := by decide +kernel
theorem p4_64_1 : page 4 64 1 = true := by decide +kernel
theorem p4_64_2 : page 4 64 2 = true := by decide +kernel
theorem p4_64_3 : page 4 64 3 = true := by decide +kernel
theorem p4_64_4 : page 4 64 4 = true := by decide +kernel
theorem load4 : complete 4 = true := by
  simp only [complete,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact p4_16_0
    · exact p4_16_1
    · exact p4_16_2
    · exact p4_16_3
    · exact p4_16_4
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact p4_32_0
    · exact p4_32_1
    · exact p4_32_2
    · exact p4_32_3
    · exact p4_32_4
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact p4_64_0
    · exact p4_64_1
    · exact p4_64_2
    · exact p4_64_3
    · exact p4_64_4
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact p4_16_5
    · exact p4_16_6
    · exact p4_16_7
    · exact p4_16_8
    · exact p4_16_9
    · exact p4_16_10
#print axioms load4
end Uniform2754.Small.Panel.Book
