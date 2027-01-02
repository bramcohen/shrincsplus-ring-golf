import Uniform2752FinalPProductFullLowDefs

/-!
Statement and proofs; built by the lead before landing.

Statement first. Base-`2 ^ 768` kernel certificate `collapsedRows768_4` and exact template
identity `fullLow_template_eq_4` for shape `4` across all `k + m ≤ 28` and `i ≤ k + m`,
verified against `Reentry.ChainBins.Spill.plane4`.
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

/-- Collapsed `(ok, IntTree)` pair for `Dense.S4.data` at shape `4`. -/
def col4 : Bool × IntTree :=
  collapsePlane 12 kt4 (planeSide 4) Uniform2754.Small.Packed.Dense.S4.data

theorem wf4_ok : KeyTree.wf 12 kt4 = true := by decide +kernel

theorem col4_ok : col4.1 = true := by decide +kernel

theorem row4_0 : checkCenterRow768 12 kt4 col4.2 fullLow 4 0 = true := by decide +kernel
theorem row4_1 : checkCenterRow768 12 kt4 col4.2 fullLow 4 1 = true := by decide +kernel
theorem row4_2 : checkCenterRow768 12 kt4 col4.2 fullLow 4 2 = true := by decide +kernel
theorem row4_3 : checkCenterRow768 12 kt4 col4.2 fullLow 4 3 = true := by decide +kernel
theorem row4_4 : checkCenterRow768 12 kt4 col4.2 fullLow 4 4 = true := by decide +kernel
theorem row4_5 : checkCenterRow768 12 kt4 col4.2 fullLow 4 5 = true := by decide +kernel
theorem row4_6 : checkCenterRow768 12 kt4 col4.2 fullLow 4 6 = true := by decide +kernel
theorem row4_7 : checkCenterRow768 12 kt4 col4.2 fullLow 4 7 = true := by decide +kernel
theorem row4_8 : checkCenterRow768 12 kt4 col4.2 fullLow 4 8 = true := by decide +kernel
theorem row4_9 : checkCenterRow768 12 kt4 col4.2 fullLow 4 9 = true := by decide +kernel
theorem row4_10 : checkCenterRow768 12 kt4 col4.2 fullLow 4 10 = true := by decide +kernel
theorem row4_11 : checkCenterRow768 12 kt4 col4.2 fullLow 4 11 = true := by decide +kernel
theorem row4_12 : checkCenterRow768 12 kt4 col4.2 fullLow 4 12 = true := by decide +kernel
theorem row4_13 : checkCenterRow768 12 kt4 col4.2 fullLow 4 13 = true := by decide +kernel
theorem row4_14 : checkCenterRow768 12 kt4 col4.2 fullLow 4 14 = true := by decide +kernel
theorem row4_15 : checkCenterRow768 12 kt4 col4.2 fullLow 4 15 = true := by decide +kernel
theorem row4_16 : checkCenterRow768 12 kt4 col4.2 fullLow 4 16 = true := by decide +kernel
theorem row4_17 : checkCenterRow768 12 kt4 col4.2 fullLow 4 17 = true := by decide +kernel
theorem row4_18 : checkCenterRow768 12 kt4 col4.2 fullLow 4 18 = true := by decide +kernel
theorem row4_19 : checkCenterRow768 12 kt4 col4.2 fullLow 4 19 = true := by decide +kernel
theorem row4_20 : checkCenterRow768 12 kt4 col4.2 fullLow 4 20 = true := by decide +kernel
theorem row4_21 : checkCenterRow768 12 kt4 col4.2 fullLow 4 21 = true := by decide +kernel
theorem row4_22 : checkCenterRow768 12 kt4 col4.2 fullLow 4 22 = true := by decide +kernel
theorem row4_23 : checkCenterRow768 12 kt4 col4.2 fullLow 4 23 = true := by decide +kernel
theorem row4_24 : checkCenterRow768 12 kt4 col4.2 fullLow 4 24 = true := by decide +kernel
theorem row4_25 : checkCenterRow768 12 kt4 col4.2 fullLow 4 25 = true := by decide +kernel
theorem row4_26 : checkCenterRow768 12 kt4 col4.2 fullLow 4 26 = true := by decide +kernel
theorem row4_27 : checkCenterRow768 12 kt4 col4.2 fullLow 4 27 = true := by decide +kernel
theorem row4_28 : checkCenterRow768 12 kt4 col4.2 fullLow 4 28 = true := by decide +kernel

theorem row4_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 12 kt4 col4.2 fullLow 4 k = true := by
  interval_cases k
  · exact row4_0
  · exact row4_1
  · exact row4_2
  · exact row4_3
  · exact row4_4
  · exact row4_5
  · exact row4_6
  · exact row4_7
  · exact row4_8
  · exact row4_9
  · exact row4_10
  · exact row4_11
  · exact row4_12
  · exact row4_13
  · exact row4_14
  · exact row4_15
  · exact row4_16
  · exact row4_17
  · exact row4_18
  · exact row4_19
  · exact row4_20
  · exact row4_21
  · exact row4_22
  · exact row4_23
  · exact row4_24
  · exact row4_25
  · exact row4_26
  · exact row4_27
  · exact row4_28

/-- Full base-`2 ^ 768` survivor certificate for shape `4`. -/
theorem collapsedRows768_4 :
    checkCollapsedRows768 12 kt4
      (collapsePlane 12 kt4 (planeSide 4) Uniform2754.Small.Packed.Dense.S4.data)
      fullLow 4 = true :=
  collapsedRows768_of_parts wf4_ok col4_ok row4_all

noncomputable section

/-- Exact template equality `Spill.template 4 k m i = fullLow 4 k m i` for all `k + m ≤ 28`, `i ≤ k + m`. -/
theorem fullLow_template_eq_4 {k m : ℕ} (hk : k + m ≤ 28) {i : ℕ} (hi : i ≤ k + m) :
    Reentry.ChainBins.Spill.template 4 k m i = fullLow 4 k m i :=
  template_eq_of_collapsedRows768 (by norm_num : 4 < 6)
    Reentry.ChainBins.Spill.plane4 collapsedRows768_4 hk hi

end
end Uniform2754.ChainDetailed.Product
