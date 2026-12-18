import Uniform2754SmallPanelBook
import Uniform2754ChainCompactFullDaily
import Uniform2754SmallPanelLast
namespace Uniform2754.Small.Panel.Book
open ChainCompact.Full
set_option maxHeartbeats 150000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 240000
set_option profiler true
set_option Elab.async false
theorem p5_16_0 : page 5 16 0 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_16_1 : page 5 16 1 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_16_2 : page 5 16 2 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_16_3 : page 5 16 3 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_16_4 : page 5 16 4 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_16_5 : page 5 16 5 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_16_6 : page 5 16 6 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_16_7 : page 5 16 7 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_16_8 : page 5 16 8 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_16_9 : page 5 16 9 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_16_10_0_0 : stripe 5 16 10 0 0 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_0_1 : stripe 5 16 10 0 1 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_0_2 : stripe 5 16 10 0 2 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_0_3 : stripe 5 16 10 0 3 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_0_4 : stripe 5 16 10 0 4 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_0_5 : stripe 5 16 10 0 5 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_0 : sectionAt 5 16 10 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 6 at h
  interval_cases j
  · exact p5_16_10_0_0
  · exact p5_16_10_0_1
  · exact p5_16_10_0_2
  · exact p5_16_10_0_3
  · exact p5_16_10_0_4
  · exact p5_16_10_0_5
theorem p5_16_10_1_0 : stripe 5 16 10 1 0 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_1_1 : stripe 5 16 10 1 1 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_1_2 : stripe 5 16 10 1 2 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_1_3 : stripe 5 16 10 1 3 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_1_4 : stripe 5 16 10 1 4 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_1 : sectionAt 5 16 10 1 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 5 at h
  interval_cases j
  · exact p5_16_10_1_0
  · exact p5_16_10_1_1
  · exact p5_16_10_1_2
  · exact p5_16_10_1_3
  · exact p5_16_10_1_4
theorem p5_16_10_2_0 : stripe 5 16 10 2 0 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_2_1 : stripe 5 16 10 2 1 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_2_2 : stripe 5 16 10 2 2 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_2_3 : stripe 5 16 10 2 3 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_2 : sectionAt 5 16 10 2 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 4 at h
  interval_cases j
  · exact p5_16_10_2_0
  · exact p5_16_10_2_1
  · exact p5_16_10_2_2
  · exact p5_16_10_2_3
theorem p5_16_10_3_0 : stripe 5 16 10 3 0 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_3_1 : stripe 5 16 10 3 1 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_3_2 : stripe 5 16 10 3 2 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_3 : sectionAt 5 16 10 3 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 3 at h
  interval_cases j
  · exact p5_16_10_3_0
  · exact p5_16_10_3_1
  · exact p5_16_10_3_2
theorem p5_16_10_4_0 : stripe 5 16 10 4 0 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_4_1 : stripe 5 16 10 4 1 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_4 : sectionAt 5 16 10 4 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 2 at h
  interval_cases j
  · exact p5_16_10_4_0
  · exact p5_16_10_4_1
theorem p5_16_10_5_0 : stripe 5 16 10 5 0 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p5_16_10_5 : sectionAt 5 16 10 5 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 1 at h
  interval_cases j
  · exact p5_16_10_5_0
theorem p5_16_10 : page 5 16 10 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 6 at h
  interval_cases j
  · exact p5_16_10_0
  · exact p5_16_10_1
  · exact p5_16_10_2
  · exact p5_16_10_3
  · exact p5_16_10_4
  · exact p5_16_10_5
theorem p5_32_0 : page 5 32 0 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_32_1 : page 5 32 1 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_32_2 : page 5 32 2 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_32_3 : page 5 32 3 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_32_4 : page 5 32 4 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_64_0 : page 5 64 0 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_64_1 : page 5 64 1 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_64_2 : page 5 64 2 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_64_3 : page 5 64 3 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p5_64_4 : page 5 64 4 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem load5 : complete 5 = true := by
  simp only [complete,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact p5_16_0
    · exact p5_16_1
    · exact p5_16_2
    · exact p5_16_3
    · exact p5_16_4
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact p5_32_0
    · exact p5_32_1
    · exact p5_32_2
    · exact p5_32_3
    · exact p5_32_4
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact p5_64_0
    · exact p5_64_1
    · exact p5_64_2
    · exact p5_64_3
    · exact p5_64_4
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact p5_16_5
    · exact p5_16_6
    · exact p5_16_7
    · exact p5_16_8
    · exact p5_16_9
    · exact p5_16_10
#print axioms load5
end Uniform2754.Small.Panel.Book
