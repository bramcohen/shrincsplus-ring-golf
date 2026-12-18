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
theorem p6_16_0 : page 6 16 0 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p6_16_1 : page 6 16 1 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p6_16_2 : page 6 16 2 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p6_16_3_0_0 : stripe 6 16 3 0 0 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_3_0_1 : stripe 6 16 3 0 1 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_3_0_2 : stripe 6 16 3 0 2 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_3_0_3 : stripe 6 16 3 0 3 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_3_0_4 : stripe 6 16 3 0 4 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_3_0_5 : stripe 6 16 3 0 5 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_3_0_6 : stripe 6 16 3 0 6 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_3_0 : sectionAt 6 16 3 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_3_0_0
  · exact p6_16_3_0_1
  · exact p6_16_3_0_2
  · exact p6_16_3_0_3
  · exact p6_16_3_0_4
  · exact p6_16_3_0_5
  · exact p6_16_3_0_6
theorem p6_16_3_1 : sectionAt 6 16 3 1 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_3_2 : sectionAt 6 16 3 2 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_3_3 : sectionAt 6 16 3 3 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_3_4 : sectionAt 6 16 3 4 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_3_5 : sectionAt 6 16 3 5 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_3_6 : sectionAt 6 16 3 6 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_3 : page 6 16 3 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_3_0
  · exact p6_16_3_1
  · exact p6_16_3_2
  · exact p6_16_3_3
  · exact p6_16_3_4
  · exact p6_16_3_5
  · exact p6_16_3_6
theorem p6_16_4_0_0 : stripe 6 16 4 0 0 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_4_0_1 : stripe 6 16 4 0 1 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_4_0_2 : stripe 6 16 4 0 2 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_4_0_3 : stripe 6 16 4 0 3 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_4_0_4 : stripe 6 16 4 0 4 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_4_0_5 : stripe 6 16 4 0 5 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_4_0_6 : stripe 6 16 4 0 6 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_4_0 : sectionAt 6 16 4 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_4_0_0
  · exact p6_16_4_0_1
  · exact p6_16_4_0_2
  · exact p6_16_4_0_3
  · exact p6_16_4_0_4
  · exact p6_16_4_0_5
  · exact p6_16_4_0_6
theorem p6_16_4_1 : sectionAt 6 16 4 1 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_4_2 : sectionAt 6 16 4 2 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_4_3 : sectionAt 6 16 4 3 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_4_4 : sectionAt 6 16 4 4 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_4_5 : sectionAt 6 16 4 5 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_4_6 : sectionAt 6 16 4 6 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_4 : page 6 16 4 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_4_0
  · exact p6_16_4_1
  · exact p6_16_4_2
  · exact p6_16_4_3
  · exact p6_16_4_4
  · exact p6_16_4_5
  · exact p6_16_4_6
theorem p6_16_5_0_0 : stripe 6 16 5 0 0 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_5_0_1 : stripe 6 16 5 0 1 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_5_0_2 : stripe 6 16 5 0 2 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_5_0_3 : stripe 6 16 5 0 3 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_5_0_4 : stripe 6 16 5 0 4 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_5_0_5 : stripe 6 16 5 0 5 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_5_0_6 : stripe 6 16 5 0 6 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_5_0 : sectionAt 6 16 5 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_5_0_0
  · exact p6_16_5_0_1
  · exact p6_16_5_0_2
  · exact p6_16_5_0_3
  · exact p6_16_5_0_4
  · exact p6_16_5_0_5
  · exact p6_16_5_0_6
theorem p6_16_5_1 : sectionAt 6 16 5 1 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_5_2 : sectionAt 6 16 5 2 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_5_3 : sectionAt 6 16 5 3 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_5_4 : sectionAt 6 16 5 4 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_5_5 : sectionAt 6 16 5 5 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_5_6 : sectionAt 6 16 5 6 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_5 : page 6 16 5 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_5_0
  · exact p6_16_5_1
  · exact p6_16_5_2
  · exact p6_16_5_3
  · exact p6_16_5_4
  · exact p6_16_5_5
  · exact p6_16_5_6
theorem p6_16_6_0_0 : stripe 6 16 6 0 0 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_6_0_1 : stripe 6 16 6 0 1 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_6_0_2 : stripe 6 16 6 0 2 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_6_0_3 : stripe 6 16 6 0 3 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_6_0_4 : stripe 6 16 6 0 4 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_6_0_5 : stripe 6 16 6 0 5 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_6_0_6 : stripe 6 16 6 0 6 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_6_0 : sectionAt 6 16 6 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_6_0_0
  · exact p6_16_6_0_1
  · exact p6_16_6_0_2
  · exact p6_16_6_0_3
  · exact p6_16_6_0_4
  · exact p6_16_6_0_5
  · exact p6_16_6_0_6
theorem p6_16_6_1 : sectionAt 6 16 6 1 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_6_2 : sectionAt 6 16 6 2 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_6_3 : sectionAt 6 16 6 3 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_6_4 : sectionAt 6 16 6 4 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_6_5 : sectionAt 6 16 6 5 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_6_6 : sectionAt 6 16 6 6 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_6 : page 6 16 6 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_6_0
  · exact p6_16_6_1
  · exact p6_16_6_2
  · exact p6_16_6_3
  · exact p6_16_6_4
  · exact p6_16_6_5
  · exact p6_16_6_6
theorem p6_16_7_0_0 : stripe 6 16 7 0 0 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_7_0_1 : stripe 6 16 7 0 1 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_7_0_2 : stripe 6 16 7 0 2 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_7_0_3 : stripe 6 16 7 0 3 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_7_0_4 : stripe 6 16 7 0 4 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_7_0_5 : stripe 6 16 7 0 5 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_7_0_6 : stripe 6 16 7 0 6 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_7_0 : sectionAt 6 16 7 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_7_0_0
  · exact p6_16_7_0_1
  · exact p6_16_7_0_2
  · exact p6_16_7_0_3
  · exact p6_16_7_0_4
  · exact p6_16_7_0_5
  · exact p6_16_7_0_6
theorem p6_16_7_1 : sectionAt 6 16 7 1 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_7_2 : sectionAt 6 16 7 2 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_7_3 : sectionAt 6 16 7 3 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_7_4 : sectionAt 6 16 7 4 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_7_5 : sectionAt 6 16 7 5 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_7_6 : sectionAt 6 16 7 6 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_7 : page 6 16 7 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_7_0
  · exact p6_16_7_1
  · exact p6_16_7_2
  · exact p6_16_7_3
  · exact p6_16_7_4
  · exact p6_16_7_5
  · exact p6_16_7_6
theorem p6_16_8_0_0 : stripe 6 16 8 0 0 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_8_0_1 : stripe 6 16 8 0 1 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_8_0_2 : stripe 6 16 8 0 2 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_8_0_3 : stripe 6 16 8 0 3 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_8_0_4 : stripe 6 16 8 0 4 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_8_0_5 : stripe 6 16 8 0 5 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_8_0_6 : stripe 6 16 8 0 6 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_8_0 : sectionAt 6 16 8 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_8_0_0
  · exact p6_16_8_0_1
  · exact p6_16_8_0_2
  · exact p6_16_8_0_3
  · exact p6_16_8_0_4
  · exact p6_16_8_0_5
  · exact p6_16_8_0_6
theorem p6_16_8_1 : sectionAt 6 16 8 1 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_8_2 : sectionAt 6 16 8 2 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_8_3 : sectionAt 6 16 8 3 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_8_4 : sectionAt 6 16 8 4 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_8_5 : sectionAt 6 16 8 5 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_8_6 : sectionAt 6 16 8 6 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_8 : page 6 16 8 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_8_0
  · exact p6_16_8_1
  · exact p6_16_8_2
  · exact p6_16_8_3
  · exact p6_16_8_4
  · exact p6_16_8_5
  · exact p6_16_8_6
theorem p6_16_9_0_0 : stripe 6 16 9 0 0 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_9_0_1 : stripe 6 16 9 0 1 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_9_0_2 : stripe 6 16 9 0 2 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_9_0_3 : stripe 6 16 9 0 3 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_9_0_4 : stripe 6 16 9 0 4 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_9_0_5 : stripe 6 16 9 0 5 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_9_0_6 : stripe 6 16 9 0 6 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_16_9_0 : sectionAt 6 16 9 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_9_0_0
  · exact p6_16_9_0_1
  · exact p6_16_9_0_2
  · exact p6_16_9_0_3
  · exact p6_16_9_0_4
  · exact p6_16_9_0_5
  · exact p6_16_9_0_6
theorem p6_16_9_1 : sectionAt 6 16 9 1 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_9_2 : sectionAt 6 16 9 2 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_9_3 : sectionAt 6 16 9 3 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_9_4 : sectionAt 6 16 9 4 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_9_5 : sectionAt 6 16 9 5 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_9_6 : sectionAt 6 16 9 6 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_16_9 : page 6 16 9 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_9_0
  · exact p6_16_9_1
  · exact p6_16_9_2
  · exact p6_16_9_3
  · exact p6_16_9_4
  · exact p6_16_9_5
  · exact p6_16_9_6
theorem p6_16_10_0_0_0 : EndFast.slice 6 0 0 0 = true := by decide +kernel
theorem p6_16_10_0_0_1 : EndFast.slice 6 0 0 1 = true := by decide +kernel
theorem p6_16_10_0_0_2 : EndFast.slice 6 0 0 2 = true := by decide +kernel
theorem p6_16_10_0_0_3 : EndFast.slice 6 0 0 3 = true := by decide +kernel
theorem p6_16_10_0_0_4 : EndFast.slice 6 0 0 4 = true := by decide +kernel
theorem p6_16_10_0_0_5 : EndFast.slice 6 0 0 5 = true := by decide +kernel
theorem p6_16_10_0_0_6 : EndFast.slice 6 0 0 6 = true := by decide +kernel
theorem p6_16_10_0_0 : stripe 6 16 10 0 0 = true := by
  rw [←EndFast.band_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_10_0_0_0
  · exact p6_16_10_0_0_1
  · exact p6_16_10_0_0_2
  · exact p6_16_10_0_0_3
  · exact p6_16_10_0_0_4
  · exact p6_16_10_0_0_5
  · exact p6_16_10_0_0_6
theorem p6_16_10_0_1 : stripe 6 16 10 0 1 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_0_2 : stripe 6 16 10 0 2 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_0_3 : stripe 6 16 10 0 3 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_0_4 : stripe 6 16 10 0 4 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_0_5 : stripe 6 16 10 0 5 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_0_6 : stripe 6 16 10 0 6 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_0 : sectionAt 6 16 10 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_10_0_0
  · exact p6_16_10_0_1
  · exact p6_16_10_0_2
  · exact p6_16_10_0_3
  · exact p6_16_10_0_4
  · exact p6_16_10_0_5
  · exact p6_16_10_0_6
theorem p6_16_10_1_0 : stripe 6 16 10 1 0 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_1_1 : stripe 6 16 10 1 1 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_1_2 : stripe 6 16 10 1 2 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_1_3 : stripe 6 16 10 1 3 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_1_4 : stripe 6 16 10 1 4 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_1_5 : stripe 6 16 10 1 5 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_1 : sectionAt 6 16 10 1 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 6 at h
  interval_cases j
  · exact p6_16_10_1_0
  · exact p6_16_10_1_1
  · exact p6_16_10_1_2
  · exact p6_16_10_1_3
  · exact p6_16_10_1_4
  · exact p6_16_10_1_5
theorem p6_16_10_2_0 : stripe 6 16 10 2 0 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_2_1 : stripe 6 16 10 2 1 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_2_2 : stripe 6 16 10 2 2 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_2_3 : stripe 6 16 10 2 3 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_2_4 : stripe 6 16 10 2 4 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_2 : sectionAt 6 16 10 2 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 5 at h
  interval_cases j
  · exact p6_16_10_2_0
  · exact p6_16_10_2_1
  · exact p6_16_10_2_2
  · exact p6_16_10_2_3
  · exact p6_16_10_2_4
theorem p6_16_10_3_0 : stripe 6 16 10 3 0 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_3_1 : stripe 6 16 10 3 1 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_3_2 : stripe 6 16 10 3 2 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_3_3 : stripe 6 16 10 3 3 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_3 : sectionAt 6 16 10 3 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 4 at h
  interval_cases j
  · exact p6_16_10_3_0
  · exact p6_16_10_3_1
  · exact p6_16_10_3_2
  · exact p6_16_10_3_3
theorem p6_16_10_4_0 : stripe 6 16 10 4 0 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_4_1 : stripe 6 16 10 4 1 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_4_2 : stripe 6 16 10 4 2 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_4 : sectionAt 6 16 10 4 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 3 at h
  interval_cases j
  · exact p6_16_10_4_0
  · exact p6_16_10_4_1
  · exact p6_16_10_4_2
theorem p6_16_10_5_0 : stripe 6 16 10 5 0 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_5_1 : stripe 6 16 10 5 1 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_5 : sectionAt 6 16 10 5 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 2 at h
  interval_cases j
  · exact p6_16_10_5_0
  · exact p6_16_10_5_1
theorem p6_16_10_6_0 : stripe 6 16 10 6 0 = true := by
  rw [←EndFast.band_eq]
  decide +kernel
theorem p6_16_10_6 : sectionAt 6 16 10 6 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 1 at h
  interval_cases j
  · exact p6_16_10_6_0
theorem p6_16_10 : page 6 16 10 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_16_10_0
  · exact p6_16_10_1
  · exact p6_16_10_2
  · exact p6_16_10_3
  · exact p6_16_10_4
  · exact p6_16_10_5
  · exact p6_16_10_6
theorem p6_32_0 : page 6 32 0 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p6_32_1 : page 6 32 1 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p6_32_2 : page 6 32 2 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p6_32_3_0_0 : stripe 6 32 3 0 0 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_3_0_1 : stripe 6 32 3 0 1 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_3_0_2 : stripe 6 32 3 0 2 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_3_0_3 : stripe 6 32 3 0 3 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_3_0_4 : stripe 6 32 3 0 4 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_3_0_5 : stripe 6 32 3 0 5 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_3_0_6 : stripe 6 32 3 0 6 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_3_0 : sectionAt 6 32 3 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_32_3_0_0
  · exact p6_32_3_0_1
  · exact p6_32_3_0_2
  · exact p6_32_3_0_3
  · exact p6_32_3_0_4
  · exact p6_32_3_0_5
  · exact p6_32_3_0_6
theorem p6_32_3_1 : sectionAt 6 32 3 1 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_32_3_2 : sectionAt 6 32 3 2 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_32_3_3 : sectionAt 6 32 3 3 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_32_3_4 : sectionAt 6 32 3 4 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_32_3_5 : sectionAt 6 32 3 5 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_32_3_6 : sectionAt 6 32 3 6 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_32_3 : page 6 32 3 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_32_3_0
  · exact p6_32_3_1
  · exact p6_32_3_2
  · exact p6_32_3_3
  · exact p6_32_3_4
  · exact p6_32_3_5
  · exact p6_32_3_6
theorem p6_32_4_0_0 : stripe 6 32 4 0 0 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_4_0_1 : stripe 6 32 4 0 1 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_4_0_2 : stripe 6 32 4 0 2 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_4_0_3 : stripe 6 32 4 0 3 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_4_0_4 : stripe 6 32 4 0 4 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_4_0_5 : stripe 6 32 4 0 5 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_4_0_6 : stripe 6 32 4 0 6 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_32_4_0 : sectionAt 6 32 4 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_32_4_0_0
  · exact p6_32_4_0_1
  · exact p6_32_4_0_2
  · exact p6_32_4_0_3
  · exact p6_32_4_0_4
  · exact p6_32_4_0_5
  · exact p6_32_4_0_6
theorem p6_32_4_1 : sectionAt 6 32 4 1 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_32_4_2 : sectionAt 6 32 4 2 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_32_4_3 : sectionAt 6 32 4 3 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_32_4_4 : sectionAt 6 32 4 4 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_32_4_5 : sectionAt 6 32 4 5 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_32_4_6 : sectionAt 6 32 4 6 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_32_4 : page 6 32 4 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_32_4_0
  · exact p6_32_4_1
  · exact p6_32_4_2
  · exact p6_32_4_3
  · exact p6_32_4_4
  · exact p6_32_4_5
  · exact p6_32_4_6
theorem p6_64_0 : page 6 64 0 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p6_64_1 : page 6 64 1 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p6_64_2 : page 6 64 2 = true := by
  rw [page_eq,←Daily.pageEq]
  decide +kernel
theorem p6_64_3_0_0 : stripe 6 64 3 0 0 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_3_0_1 : stripe 6 64 3 0 1 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_3_0_2 : stripe 6 64 3 0 2 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_3_0_3 : stripe 6 64 3 0 3 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_3_0_4 : stripe 6 64 3 0 4 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_3_0_5 : stripe 6 64 3 0 5 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_3_0_6 : stripe 6 64 3 0 6 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_3_0 : sectionAt 6 64 3 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_64_3_0_0
  · exact p6_64_3_0_1
  · exact p6_64_3_0_2
  · exact p6_64_3_0_3
  · exact p6_64_3_0_4
  · exact p6_64_3_0_5
  · exact p6_64_3_0_6
theorem p6_64_3_1 : sectionAt 6 64 3 1 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_64_3_2 : sectionAt 6 64 3 2 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_64_3_3 : sectionAt 6 64 3 3 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_64_3_4 : sectionAt 6 64 3 4 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_64_3_5 : sectionAt 6 64 3 5 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_64_3_6 : sectionAt 6 64 3 6 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_64_3 : page 6 64 3 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_64_3_0
  · exact p6_64_3_1
  · exact p6_64_3_2
  · exact p6_64_3_3
  · exact p6_64_3_4
  · exact p6_64_3_5
  · exact p6_64_3_6
theorem p6_64_4_0_0 : stripe 6 64 4 0 0 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_4_0_1 : stripe 6 64 4 0 1 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_4_0_2 : stripe 6 64 4 0 2 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_4_0_3 : stripe 6 64 4 0 3 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_4_0_4 : stripe 6 64 4 0 4 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_4_0_5 : stripe 6 64 4 0 5 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_4_0_6 : stripe 6 64 4 0 6 = true := by
  rw [←Daily.stripeEq]
  decide +kernel
theorem p6_64_4_0 : sectionAt 6 64 4 0 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_64_4_0_0
  · exact p6_64_4_0_1
  · exact p6_64_4_0_2
  · exact p6_64_4_0_3
  · exact p6_64_4_0_4
  · exact p6_64_4_0_5
  · exact p6_64_4_0_6
theorem p6_64_4_1 : sectionAt 6 64 4 1 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_64_4_2 : sectionAt 6 64 4 2 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_64_4_3 : sectionAt 6 64 4 3 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_64_4_4 : sectionAt 6 64 4 4 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_64_4_5 : sectionAt 6 64 4 5 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_64_4_6 : sectionAt 6 64 4 6 = true := by
  rw [←Daily.lineEq]
  decide +kernel
theorem p6_64_4 : page 6 64 4 = true := by
  rw [page_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range.mp hj
  change j < 7 at h
  interval_cases j
  · exact p6_64_4_0
  · exact p6_64_4_1
  · exact p6_64_4_2
  · exact p6_64_4_3
  · exact p6_64_4_4
  · exact p6_64_4_5
  · exact p6_64_4_6
theorem load6 : complete 6 = true := by
  simp only [complete,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact p6_16_0
    · exact p6_16_1
    · exact p6_16_2
    · exact p6_16_3
    · exact p6_16_4
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact p6_32_0
    · exact p6_32_1
    · exact p6_32_2
    · exact p6_32_3
    · exact p6_32_4
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact p6_64_0
    · exact p6_64_1
    · exact p6_64_2
    · exact p6_64_3
    · exact p6_64_4
  · apply List.all_eq_true.mpr
    intro j hj
    have hb := List.mem_range.mp hj
    interval_cases j
    · exact p6_16_5
    · exact p6_16_6
    · exact p6_16_7
    · exact p6_16_8
    · exact p6_16_9
    · exact p6_16_10
#print axioms load6
end Uniform2754.Small.Panel.Book
