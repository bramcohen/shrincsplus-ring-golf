import Uniform2752FinalPProductFullLowDefs
set_option profiler true
set_option profiler.threshold 100
section

/-!
Statement and proofs; built by the lead before landing.

Statement first. Base-`2 ^ 768` kernel certificate `collapsedRows768_2` and exact template
identity `fullLow_template_eq_2` for shape `2` across all `k + m ≤ 28` and `i ≤ k + m`,
verified against `Reentry.ChainBins.Spill.plane2`.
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

/-- Collapsed `(ok, IntTree)` pair for `Dense.S2.data` at shape `2`. -/
def col2 : Bool × IntTree :=
  collapsePlane 10 kt2 (planeSide 2) Uniform2754.Small.Packed.Dense.S2.data

theorem wf2_ok : KeyTree.wf 10 kt2 = true := by decide +kernel

theorem col2_ok : col2.1 = true := by decide +kernel

theorem row2_0 : checkCenterRow768 10 kt2 col2.2 fullLow 2 0 = true := by decide +kernel
theorem row2_1 : checkCenterRow768 10 kt2 col2.2 fullLow 2 1 = true := by decide +kernel
theorem row2_2 : checkCenterRow768 10 kt2 col2.2 fullLow 2 2 = true := by decide +kernel
theorem row2_3 : checkCenterRow768 10 kt2 col2.2 fullLow 2 3 = true := by decide +kernel
theorem row2_4 : checkCenterRow768 10 kt2 col2.2 fullLow 2 4 = true := by decide +kernel
theorem row2_5 : checkCenterRow768 10 kt2 col2.2 fullLow 2 5 = true := by decide +kernel
theorem row2_6 : checkCenterRow768 10 kt2 col2.2 fullLow 2 6 = true := by decide +kernel
theorem row2_7 : checkCenterRow768 10 kt2 col2.2 fullLow 2 7 = true := by decide +kernel
theorem row2_8 : checkCenterRow768 10 kt2 col2.2 fullLow 2 8 = true := by decide +kernel
theorem row2_9 : checkCenterRow768 10 kt2 col2.2 fullLow 2 9 = true := by decide +kernel
theorem row2_10 : checkCenterRow768 10 kt2 col2.2 fullLow 2 10 = true := by decide +kernel
theorem row2_11 : checkCenterRow768 10 kt2 col2.2 fullLow 2 11 = true := by decide +kernel
theorem row2_12 : checkCenterRow768 10 kt2 col2.2 fullLow 2 12 = true := by decide +kernel
theorem row2_13 : checkCenterRow768 10 kt2 col2.2 fullLow 2 13 = true := by decide +kernel
theorem row2_14 : checkCenterRow768 10 kt2 col2.2 fullLow 2 14 = true := by decide +kernel
theorem row2_15 : checkCenterRow768 10 kt2 col2.2 fullLow 2 15 = true := by decide +kernel
theorem row2_16 : checkCenterRow768 10 kt2 col2.2 fullLow 2 16 = true := by decide +kernel
theorem row2_17 : checkCenterRow768 10 kt2 col2.2 fullLow 2 17 = true := by decide +kernel
theorem row2_18 : checkCenterRow768 10 kt2 col2.2 fullLow 2 18 = true := by decide +kernel
theorem row2_19 : checkCenterRow768 10 kt2 col2.2 fullLow 2 19 = true := by decide +kernel
theorem row2_20 : checkCenterRow768 10 kt2 col2.2 fullLow 2 20 = true := by decide +kernel
theorem row2_21 : checkCenterRow768 10 kt2 col2.2 fullLow 2 21 = true := by decide +kernel
theorem row2_22 : checkCenterRow768 10 kt2 col2.2 fullLow 2 22 = true := by decide +kernel
theorem row2_23 : checkCenterRow768 10 kt2 col2.2 fullLow 2 23 = true := by decide +kernel
theorem row2_24 : checkCenterRow768 10 kt2 col2.2 fullLow 2 24 = true := by decide +kernel
theorem row2_25 : checkCenterRow768 10 kt2 col2.2 fullLow 2 25 = true := by decide +kernel
theorem row2_26 : checkCenterRow768 10 kt2 col2.2 fullLow 2 26 = true := by decide +kernel
theorem row2_27 : checkCenterRow768 10 kt2 col2.2 fullLow 2 27 = true := by decide +kernel
theorem row2_28 : checkCenterRow768 10 kt2 col2.2 fullLow 2 28 = true := by decide +kernel

theorem row2_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 10 kt2 col2.2 fullLow 2 k = true := by
  interval_cases k
  · exact row2_0
  · exact row2_1
  · exact row2_2
  · exact row2_3
  · exact row2_4
  · exact row2_5
  · exact row2_6
  · exact row2_7
  · exact row2_8
  · exact row2_9
  · exact row2_10
  · exact row2_11
  · exact row2_12
  · exact row2_13
  · exact row2_14
  · exact row2_15
  · exact row2_16
  · exact row2_17
  · exact row2_18
  · exact row2_19
  · exact row2_20
  · exact row2_21
  · exact row2_22
  · exact row2_23
  · exact row2_24
  · exact row2_25
  · exact row2_26
  · exact row2_27
  · exact row2_28

/-- Full base-`2 ^ 768` survivor certificate for shape `2`. -/
theorem collapsedRows768_2 :
    checkCollapsedRows768 10 kt2
      (collapsePlane 10 kt2 (planeSide 2) Uniform2754.Small.Packed.Dense.S2.data)
      fullLow 2 = true :=
  collapsedRows768_of_parts wf2_ok col2_ok row2_all

noncomputable section

/-- Exact template equality `Spill.template 2 k m i = fullLow 2 k m i` for all `k + m ≤ 28`, `i ≤ k + m`. -/
theorem fullLow_template_eq_2 {k m : ℕ} (hk : k + m ≤ 28) {i : ℕ} (hi : i ≤ k + m) :
    Reentry.ChainBins.Spill.template 2 k m i = fullLow 2 k m i :=
  template_eq_of_collapsedRows768 (by norm_num : 2 < 6)
    Reentry.ChainBins.Spill.plane2 collapsedRows768_2 hk hi

#print axioms collapsedRows768_2
#print axioms fullLow_template_eq_2
end
end Uniform2754.ChainDetailed.Product
end
