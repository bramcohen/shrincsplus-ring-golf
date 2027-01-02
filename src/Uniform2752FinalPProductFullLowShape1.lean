import Uniform2752FinalPProductFullLowDefs

/-!
Statement and proofs; built by the lead before landing.

Statement first. Base-`2 ^ 768` kernel certificate `collapsedRows768_1` and exact template
identity `fullLow_template_eq_1` for shape `1` across all `k + m ≤ 28` and `i ≤ k + m`,
verified against `Reentry.ChainBins.Spill.plane1`.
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

/-- Collapsed `(ok, IntTree)` pair for `Dense.S1.data` at shape `1`. -/
def col1 : Bool × IntTree :=
  collapsePlane 9 kt1 (planeSide 1) Uniform2754.Small.Packed.Dense.S1.data

theorem wf1_ok : KeyTree.wf 9 kt1 = true := by decide +kernel

theorem col1_ok : col1.1 = true := by decide +kernel

theorem row1_0 : checkCenterRow768 9 kt1 col1.2 fullLow 1 0 = true := by decide +kernel
theorem row1_1 : checkCenterRow768 9 kt1 col1.2 fullLow 1 1 = true := by decide +kernel
theorem row1_2 : checkCenterRow768 9 kt1 col1.2 fullLow 1 2 = true := by decide +kernel
theorem row1_3 : checkCenterRow768 9 kt1 col1.2 fullLow 1 3 = true := by decide +kernel
theorem row1_4 : checkCenterRow768 9 kt1 col1.2 fullLow 1 4 = true := by decide +kernel
theorem row1_5 : checkCenterRow768 9 kt1 col1.2 fullLow 1 5 = true := by decide +kernel
theorem row1_6 : checkCenterRow768 9 kt1 col1.2 fullLow 1 6 = true := by decide +kernel
theorem row1_7 : checkCenterRow768 9 kt1 col1.2 fullLow 1 7 = true := by decide +kernel
theorem row1_8 : checkCenterRow768 9 kt1 col1.2 fullLow 1 8 = true := by decide +kernel
theorem row1_9 : checkCenterRow768 9 kt1 col1.2 fullLow 1 9 = true := by decide +kernel
theorem row1_10 : checkCenterRow768 9 kt1 col1.2 fullLow 1 10 = true := by decide +kernel
theorem row1_11 : checkCenterRow768 9 kt1 col1.2 fullLow 1 11 = true := by decide +kernel
theorem row1_12 : checkCenterRow768 9 kt1 col1.2 fullLow 1 12 = true := by decide +kernel
theorem row1_13 : checkCenterRow768 9 kt1 col1.2 fullLow 1 13 = true := by decide +kernel
theorem row1_14 : checkCenterRow768 9 kt1 col1.2 fullLow 1 14 = true := by decide +kernel
theorem row1_15 : checkCenterRow768 9 kt1 col1.2 fullLow 1 15 = true := by decide +kernel
theorem row1_16 : checkCenterRow768 9 kt1 col1.2 fullLow 1 16 = true := by decide +kernel
theorem row1_17 : checkCenterRow768 9 kt1 col1.2 fullLow 1 17 = true := by decide +kernel
theorem row1_18 : checkCenterRow768 9 kt1 col1.2 fullLow 1 18 = true := by decide +kernel
theorem row1_19 : checkCenterRow768 9 kt1 col1.2 fullLow 1 19 = true := by decide +kernel
theorem row1_20 : checkCenterRow768 9 kt1 col1.2 fullLow 1 20 = true := by decide +kernel
theorem row1_21 : checkCenterRow768 9 kt1 col1.2 fullLow 1 21 = true := by decide +kernel
theorem row1_22 : checkCenterRow768 9 kt1 col1.2 fullLow 1 22 = true := by decide +kernel
theorem row1_23 : checkCenterRow768 9 kt1 col1.2 fullLow 1 23 = true := by decide +kernel
theorem row1_24 : checkCenterRow768 9 kt1 col1.2 fullLow 1 24 = true := by decide +kernel
theorem row1_25 : checkCenterRow768 9 kt1 col1.2 fullLow 1 25 = true := by decide +kernel
theorem row1_26 : checkCenterRow768 9 kt1 col1.2 fullLow 1 26 = true := by decide +kernel
theorem row1_27 : checkCenterRow768 9 kt1 col1.2 fullLow 1 27 = true := by decide +kernel
theorem row1_28 : checkCenterRow768 9 kt1 col1.2 fullLow 1 28 = true := by decide +kernel

theorem row1_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 9 kt1 col1.2 fullLow 1 k = true := by
  interval_cases k
  · exact row1_0
  · exact row1_1
  · exact row1_2
  · exact row1_3
  · exact row1_4
  · exact row1_5
  · exact row1_6
  · exact row1_7
  · exact row1_8
  · exact row1_9
  · exact row1_10
  · exact row1_11
  · exact row1_12
  · exact row1_13
  · exact row1_14
  · exact row1_15
  · exact row1_16
  · exact row1_17
  · exact row1_18
  · exact row1_19
  · exact row1_20
  · exact row1_21
  · exact row1_22
  · exact row1_23
  · exact row1_24
  · exact row1_25
  · exact row1_26
  · exact row1_27
  · exact row1_28

/-- Full base-`2 ^ 768` survivor certificate for shape `1`. -/
theorem collapsedRows768_1 :
    checkCollapsedRows768 9 kt1
      (collapsePlane 9 kt1 (planeSide 1) Uniform2754.Small.Packed.Dense.S1.data)
      fullLow 1 = true :=
  collapsedRows768_of_parts wf1_ok col1_ok row1_all

noncomputable section

/-- Exact template equality `Spill.template 1 k m i = fullLow 1 k m i` for all `k + m ≤ 28`, `i ≤ k + m`. -/
theorem fullLow_template_eq_1 {k m : ℕ} (hk : k + m ≤ 28) {i : ℕ} (hi : i ≤ k + m) :
    Reentry.ChainBins.Spill.template 1 k m i = fullLow 1 k m i :=
  template_eq_of_collapsedRows768 (by norm_num : 1 < 6)
    Reentry.ChainBins.Spill.plane1 collapsedRows768_1 hk hi

end
end Uniform2754.ChainDetailed.Product
