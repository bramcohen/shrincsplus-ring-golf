import Uniform2752FinalPProductFullLowDefs

/-!
Statement and proofs; built by the lead before landing.

Statement first. Base-`2 ^ 768` kernel certificate `collapsedRows768_5` and exact template
identity `fullLow_template_eq_5` for shape `5` across all `k + m ≤ 28` and `i ≤ k + m`,
verified against `Reentry.ChainBins.Spill.plane5`.
Namespace `Uniform2754.ChainDetailed.Product`.
Status of pieces: all declarations in this module are status (a) (zero open inputs).
-/
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame.Alias29

/-- Collapsed `(ok, IntTree)` pair for `Dense.S5.data` at shape `5`. -/
def col5 : Bool × IntTree :=
  collapsePlane 11 kt5 (planeSide 5) Uniform2754.Small.Packed.Dense.S5.data

theorem wf5_ok : KeyTree.wf 11 kt5 = true := by decide +kernel

theorem col5_ok : col5.1 = true := by decide +kernel

theorem row5_0 : checkCenterRow768 11 kt5 col5.2 fullLow 5 0 = true := by decide +kernel
theorem row5_1 : checkCenterRow768 11 kt5 col5.2 fullLow 5 1 = true := by decide +kernel
theorem row5_2 : checkCenterRow768 11 kt5 col5.2 fullLow 5 2 = true := by decide +kernel
theorem row5_3 : checkCenterRow768 11 kt5 col5.2 fullLow 5 3 = true := by decide +kernel
theorem row5_4 : checkCenterRow768 11 kt5 col5.2 fullLow 5 4 = true := by decide +kernel
theorem row5_5 : checkCenterRow768 11 kt5 col5.2 fullLow 5 5 = true := by decide +kernel
theorem row5_6 : checkCenterRow768 11 kt5 col5.2 fullLow 5 6 = true := by decide +kernel
theorem row5_7 : checkCenterRow768 11 kt5 col5.2 fullLow 5 7 = true := by decide +kernel
theorem row5_8 : checkCenterRow768 11 kt5 col5.2 fullLow 5 8 = true := by decide +kernel
theorem row5_9 : checkCenterRow768 11 kt5 col5.2 fullLow 5 9 = true := by decide +kernel
theorem row5_10 : checkCenterRow768 11 kt5 col5.2 fullLow 5 10 = true := by decide +kernel
theorem row5_11 : checkCenterRow768 11 kt5 col5.2 fullLow 5 11 = true := by decide +kernel
theorem row5_12 : checkCenterRow768 11 kt5 col5.2 fullLow 5 12 = true := by decide +kernel
theorem row5_13 : checkCenterRow768 11 kt5 col5.2 fullLow 5 13 = true := by decide +kernel
theorem row5_14 : checkCenterRow768 11 kt5 col5.2 fullLow 5 14 = true := by decide +kernel
theorem row5_15 : checkCenterRow768 11 kt5 col5.2 fullLow 5 15 = true := by decide +kernel
theorem row5_16 : checkCenterRow768 11 kt5 col5.2 fullLow 5 16 = true := by decide +kernel
theorem row5_17 : checkCenterRow768 11 kt5 col5.2 fullLow 5 17 = true := by decide +kernel
theorem row5_18 : checkCenterRow768 11 kt5 col5.2 fullLow 5 18 = true := by decide +kernel
theorem row5_19 : checkCenterRow768 11 kt5 col5.2 fullLow 5 19 = true := by decide +kernel
theorem row5_20 : checkCenterRow768 11 kt5 col5.2 fullLow 5 20 = true := by decide +kernel
theorem row5_21 : checkCenterRow768 11 kt5 col5.2 fullLow 5 21 = true := by decide +kernel
theorem row5_22 : checkCenterRow768 11 kt5 col5.2 fullLow 5 22 = true := by decide +kernel
theorem row5_23 : checkCenterRow768 11 kt5 col5.2 fullLow 5 23 = true := by decide +kernel
theorem row5_24 : checkCenterRow768 11 kt5 col5.2 fullLow 5 24 = true := by decide +kernel
theorem row5_25 : checkCenterRow768 11 kt5 col5.2 fullLow 5 25 = true := by decide +kernel
theorem row5_26 : checkCenterRow768 11 kt5 col5.2 fullLow 5 26 = true := by decide +kernel
theorem row5_27 : checkCenterRow768 11 kt5 col5.2 fullLow 5 27 = true := by decide +kernel
theorem row5_28 : checkCenterRow768 11 kt5 col5.2 fullLow 5 28 = true := by decide +kernel

theorem row5_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 11 kt5 col5.2 fullLow 5 k = true := by
  interval_cases k
  · exact row5_0
  · exact row5_1
  · exact row5_2
  · exact row5_3
  · exact row5_4
  · exact row5_5
  · exact row5_6
  · exact row5_7
  · exact row5_8
  · exact row5_9
  · exact row5_10
  · exact row5_11
  · exact row5_12
  · exact row5_13
  · exact row5_14
  · exact row5_15
  · exact row5_16
  · exact row5_17
  · exact row5_18
  · exact row5_19
  · exact row5_20
  · exact row5_21
  · exact row5_22
  · exact row5_23
  · exact row5_24
  · exact row5_25
  · exact row5_26
  · exact row5_27
  · exact row5_28

/-- Full base-`2 ^ 768` survivor certificate for shape `5`. -/
theorem collapsedRows768_5 :
    checkCollapsedRows768 11 kt5
      (collapsePlane 11 kt5 (planeSide 5) Uniform2754.Small.Packed.Dense.S5.data)
      fullLow 5 = true :=
  collapsedRows768_of_parts wf5_ok col5_ok row5_all

noncomputable section

/-- Exact template equality `Spill.template 5 k m i = fullLow 5 k m i` for all `k + m ≤ 28`, `i ≤ k + m`. -/
theorem fullLow_template_eq_5 {k m : ℕ} (hk : k + m ≤ 28) {i : ℕ} (hi : i ≤ k + m) :
    Reentry.ChainBins.Spill.template 5 k m i = fullLow 5 k m i :=
  template_eq_of_collapsedRows768 (by norm_num : 5 < 6)
    Reentry.ChainBins.Spill.plane5 collapsedRows768_5 hk hi

end
end Uniform2754.ChainDetailed.Product
