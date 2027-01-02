import Mathlib.Tactic.IntervalCases
import Uniform2752InteriorBandSieveBinsTab
import Uniform2752InteriorBandSieveBinsData5Eta0Block0
import Uniform2752InteriorBandSieveBinsData5Eta0Block3
import Uniform2752InteriorBandSieveBinsData5Eta0Block6
import Uniform2752InteriorBandSieveBinsData5Eta0Block9
import Uniform2752InteriorBandSieveBinsData5Eta1Block0
import Uniform2752InteriorBandSieveBinsData5Eta1Block3
import Uniform2752InteriorBandSieveBinsData5Eta1Block6
import Uniform2752InteriorBandSieveBinsData5Eta1Block9
import Uniform2752InteriorBandSieveBinsData5Eta2Block0
import Uniform2752InteriorBandSieveBinsData5Eta2Block3
import Uniform2752InteriorBandSieveBinsData5Eta2Block6
import Uniform2752InteriorBandSieveBinsData5Eta2Block9

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab

private theorem rects0 :
    ∀ m < 12, ∀ c < 3, goodRect 5 rows 0 m c = true := by
  intro m hm c hc
  interval_cases m <;> interval_cases c
  · exact rect0_0_0
  · exact rect0_0_1
  · exact rect0_0_2
  · exact rect0_1_0
  · exact rect0_1_1
  · exact rect0_1_2
  · exact rect0_2_0
  · exact rect0_2_1
  · exact rect0_2_2
  · exact rect0_3_0
  · exact rect0_3_1
  · exact rect0_3_2
  · exact rect0_4_0
  · exact rect0_4_1
  · exact rect0_4_2
  · exact rect0_5_0
  · exact rect0_5_1
  · exact rect0_5_2
  · exact rect0_6_0
  · exact rect0_6_1
  · exact rect0_6_2
  · exact rect0_7_0
  · exact rect0_7_1
  · exact rect0_7_2
  · exact rect0_8_0
  · exact rect0_8_1
  · exact rect0_8_2
  · exact rect0_9_0
  · exact rect0_9_1
  · exact rect0_9_2
  · exact rect0_10_0
  · exact rect0_10_1
  · exact rect0_10_2
  · exact rect0_11_0
  · exact rect0_11_1
  · exact rect0_11_2

theorem good00 : goodE 5 rows 0 0 = true :=
  goodE_of_rects 5 rows 0 0 rects0

theorem good01 : goodE 5 rows 0 1 = true :=
  goodE_of_rects 5 rows 0 1 rects0

theorem good02 : goodE 5 rows 0 2 = true :=
  goodE_of_rects 5 rows 0 2 rects0

private theorem rects1 :
    ∀ m < 12, ∀ c < 3, goodRect 5 rows 1 m c = true := by
  intro m hm c hc
  interval_cases m <;> interval_cases c
  · exact rect1_0_0
  · exact rect1_0_1
  · exact rect1_0_2
  · exact rect1_1_0
  · exact rect1_1_1
  · exact rect1_1_2
  · exact rect1_2_0
  · exact rect1_2_1
  · exact rect1_2_2
  · exact rect1_3_0
  · exact rect1_3_1
  · exact rect1_3_2
  · exact rect1_4_0
  · exact rect1_4_1
  · exact rect1_4_2
  · exact rect1_5_0
  · exact rect1_5_1
  · exact rect1_5_2
  · exact rect1_6_0
  · exact rect1_6_1
  · exact rect1_6_2
  · exact rect1_7_0
  · exact rect1_7_1
  · exact rect1_7_2
  · exact rect1_8_0
  · exact rect1_8_1
  · exact rect1_8_2
  · exact rect1_9_0
  · exact rect1_9_1
  · exact rect1_9_2
  · exact rect1_10_0
  · exact rect1_10_1
  · exact rect1_10_2
  · exact rect1_11_0
  · exact rect1_11_1
  · exact rect1_11_2

theorem good10 : goodE 5 rows 1 0 = true :=
  goodE_of_rects 5 rows 1 0 rects1

theorem good11 : goodE 5 rows 1 1 = true :=
  goodE_of_rects 5 rows 1 1 rects1

theorem good12 : goodE 5 rows 1 2 = true :=
  goodE_of_rects 5 rows 1 2 rects1

private theorem rects2 :
    ∀ m < 12, ∀ c < 3, goodRect 5 rows 2 m c = true := by
  intro m hm c hc
  interval_cases m <;> interval_cases c
  · exact rect2_0_0
  · exact rect2_0_1
  · exact rect2_0_2
  · exact rect2_1_0
  · exact rect2_1_1
  · exact rect2_1_2
  · exact rect2_2_0
  · exact rect2_2_1
  · exact rect2_2_2
  · exact rect2_3_0
  · exact rect2_3_1
  · exact rect2_3_2
  · exact rect2_4_0
  · exact rect2_4_1
  · exact rect2_4_2
  · exact rect2_5_0
  · exact rect2_5_1
  · exact rect2_5_2
  · exact rect2_6_0
  · exact rect2_6_1
  · exact rect2_6_2
  · exact rect2_7_0
  · exact rect2_7_1
  · exact rect2_7_2
  · exact rect2_8_0
  · exact rect2_8_1
  · exact rect2_8_2
  · exact rect2_9_0
  · exact rect2_9_1
  · exact rect2_9_2
  · exact rect2_10_0
  · exact rect2_10_1
  · exact rect2_10_2
  · exact rect2_11_0
  · exact rect2_11_1
  · exact rect2_11_2

theorem good20 : goodE 5 rows 2 0 = true :=
  goodE_of_rects 5 rows 2 0 rects2

theorem good21 : goodE 5 rows 2 1 = true :=
  goodE_of_rects 5 rows 2 1 rects2

theorem good22 : goodE 5 rows 2 2 = true :=
  goodE_of_rects 5 rows 2 2 rects2

theorem rows_good : good 5 rows := by
  intro eta' he part hp
  rcases (by omega : eta' = 0 ∨ eta' = 1 ∨ eta' = 2) with rfl | rfl | rfl <;>
    rcases (by omega : part = 0 ∨ part = 1 ∨ part = 2) with rfl | rfl | rfl
  · exact good00
  · exact good01
  · exact good02
  · exact good10
  · exact good11
  · exact good12
  · exact good20
  · exact good21
  · exact good22

end Uniform2752InteriorBandSieveBinsData5
