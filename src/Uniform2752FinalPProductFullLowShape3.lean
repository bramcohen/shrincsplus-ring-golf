import Uniform2752FinalPProductFullLowDefs

/-!
Statement and proofs; built by the lead before landing.

Statement first. Base-`2 ^ 768` kernel certificate `collapsedRows768_3` and exact template
identity `fullLow_template_eq_3` for shape `3` across all `k + m ≤ 28` and `i ≤ k + m`,
verified against `Reentry.ChainBins.Spill.plane3`.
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

/-- Collapsed `(ok, IntTree)` pair for `Dense.S3.data` at shape `3`. -/
def col3 : Bool × IntTree :=
  collapsePlane 11 kt3 (planeSide 3) Uniform2754.Small.Packed.Dense.S3.data

theorem wf3_ok : KeyTree.wf 11 kt3 = true := by decide +kernel

theorem col3_ok : col3.1 = true := by decide +kernel

theorem row3_0 : checkCenterRow768 11 kt3 col3.2 fullLow 3 0 = true := by decide +kernel
theorem row3_1 : checkCenterRow768 11 kt3 col3.2 fullLow 3 1 = true := by decide +kernel
theorem row3_2 : checkCenterRow768 11 kt3 col3.2 fullLow 3 2 = true := by decide +kernel
theorem row3_3 : checkCenterRow768 11 kt3 col3.2 fullLow 3 3 = true := by decide +kernel
theorem row3_4 : checkCenterRow768 11 kt3 col3.2 fullLow 3 4 = true := by decide +kernel
theorem row3_5 : checkCenterRow768 11 kt3 col3.2 fullLow 3 5 = true := by decide +kernel
theorem row3_6 : checkCenterRow768 11 kt3 col3.2 fullLow 3 6 = true := by decide +kernel
theorem row3_7 : checkCenterRow768 11 kt3 col3.2 fullLow 3 7 = true := by decide +kernel
theorem row3_8 : checkCenterRow768 11 kt3 col3.2 fullLow 3 8 = true := by decide +kernel
theorem row3_9 : checkCenterRow768 11 kt3 col3.2 fullLow 3 9 = true := by decide +kernel
theorem row3_10 : checkCenterRow768 11 kt3 col3.2 fullLow 3 10 = true := by decide +kernel
theorem row3_11 : checkCenterRow768 11 kt3 col3.2 fullLow 3 11 = true := by decide +kernel
theorem row3_12 : checkCenterRow768 11 kt3 col3.2 fullLow 3 12 = true := by decide +kernel
theorem row3_13 : checkCenterRow768 11 kt3 col3.2 fullLow 3 13 = true := by decide +kernel
theorem row3_14 : checkCenterRow768 11 kt3 col3.2 fullLow 3 14 = true := by decide +kernel
theorem row3_15 : checkCenterRow768 11 kt3 col3.2 fullLow 3 15 = true := by decide +kernel
theorem row3_16 : checkCenterRow768 11 kt3 col3.2 fullLow 3 16 = true := by decide +kernel
theorem row3_17 : checkCenterRow768 11 kt3 col3.2 fullLow 3 17 = true := by decide +kernel
theorem row3_18 : checkCenterRow768 11 kt3 col3.2 fullLow 3 18 = true := by decide +kernel
theorem row3_19 : checkCenterRow768 11 kt3 col3.2 fullLow 3 19 = true := by decide +kernel
theorem row3_20 : checkCenterRow768 11 kt3 col3.2 fullLow 3 20 = true := by decide +kernel
theorem row3_21 : checkCenterRow768 11 kt3 col3.2 fullLow 3 21 = true := by decide +kernel
theorem row3_22 : checkCenterRow768 11 kt3 col3.2 fullLow 3 22 = true := by decide +kernel
theorem row3_23 : checkCenterRow768 11 kt3 col3.2 fullLow 3 23 = true := by decide +kernel
theorem row3_24 : checkCenterRow768 11 kt3 col3.2 fullLow 3 24 = true := by decide +kernel
theorem row3_25 : checkCenterRow768 11 kt3 col3.2 fullLow 3 25 = true := by decide +kernel
theorem row3_26 : checkCenterRow768 11 kt3 col3.2 fullLow 3 26 = true := by decide +kernel
theorem row3_27 : checkCenterRow768 11 kt3 col3.2 fullLow 3 27 = true := by decide +kernel
theorem row3_28 : checkCenterRow768 11 kt3 col3.2 fullLow 3 28 = true := by decide +kernel

theorem row3_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 11 kt3 col3.2 fullLow 3 k = true := by
  interval_cases k
  · exact row3_0
  · exact row3_1
  · exact row3_2
  · exact row3_3
  · exact row3_4
  · exact row3_5
  · exact row3_6
  · exact row3_7
  · exact row3_8
  · exact row3_9
  · exact row3_10
  · exact row3_11
  · exact row3_12
  · exact row3_13
  · exact row3_14
  · exact row3_15
  · exact row3_16
  · exact row3_17
  · exact row3_18
  · exact row3_19
  · exact row3_20
  · exact row3_21
  · exact row3_22
  · exact row3_23
  · exact row3_24
  · exact row3_25
  · exact row3_26
  · exact row3_27
  · exact row3_28

/-- Full base-`2 ^ 768` survivor certificate for shape `3`. -/
theorem collapsedRows768_3 :
    checkCollapsedRows768 11 kt3
      (collapsePlane 11 kt3 (planeSide 3) Uniform2754.Small.Packed.Dense.S3.data)
      fullLow 3 = true :=
  collapsedRows768_of_parts wf3_ok col3_ok row3_all

noncomputable section

/-- Exact template equality `Spill.template 3 k m i = fullLow 3 k m i` for all `k + m ≤ 28`, `i ≤ k + m`. -/
theorem fullLow_template_eq_3 {k m : ℕ} (hk : k + m ≤ 28) {i : ℕ} (hi : i ≤ k + m) :
    Reentry.ChainBins.Spill.template 3 k m i = fullLow 3 k m i :=
  template_eq_of_collapsedRows768 (by norm_num : 3 < 6)
    Reentry.ChainBins.Spill.plane3 collapsedRows768_3 hk hi

end
end Uniform2754.ChainDetailed.Product
