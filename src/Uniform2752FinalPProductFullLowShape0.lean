import Uniform2752FinalPProductFullLowDefs

/-!
Statement and proofs; built by the lead before landing.

Statement first. Base-`2 ^ 768` kernel certificate `collapsedRows768_0` and exact template
identity `fullLow_template_eq_0` for shape `0` across all `k + m ≤ 28` and `i ≤ k + m`,
verified against `Reentry.ChainBins.Spill.plane0`.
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

/-- Collapsed `(ok, IntTree)` pair for `Dense.S0.data` at shape `0`. -/
def col0 : Bool × IntTree :=
  collapsePlane 9 kt0 (planeSide 0) Uniform2754.Small.Packed.Dense.S0.data

theorem wf0_ok : KeyTree.wf 9 kt0 = true := by decide +kernel

theorem col0_ok : col0.1 = true := by decide +kernel

theorem row0_0 : checkCenterRow768 9 kt0 col0.2 fullLow 0 0 = true := by decide +kernel
theorem row0_1 : checkCenterRow768 9 kt0 col0.2 fullLow 0 1 = true := by decide +kernel
theorem row0_2 : checkCenterRow768 9 kt0 col0.2 fullLow 0 2 = true := by decide +kernel
theorem row0_3 : checkCenterRow768 9 kt0 col0.2 fullLow 0 3 = true := by decide +kernel
theorem row0_4 : checkCenterRow768 9 kt0 col0.2 fullLow 0 4 = true := by decide +kernel
theorem row0_5 : checkCenterRow768 9 kt0 col0.2 fullLow 0 5 = true := by decide +kernel
theorem row0_6 : checkCenterRow768 9 kt0 col0.2 fullLow 0 6 = true := by decide +kernel
theorem row0_7 : checkCenterRow768 9 kt0 col0.2 fullLow 0 7 = true := by decide +kernel
theorem row0_8 : checkCenterRow768 9 kt0 col0.2 fullLow 0 8 = true := by decide +kernel
theorem row0_9 : checkCenterRow768 9 kt0 col0.2 fullLow 0 9 = true := by decide +kernel
theorem row0_10 : checkCenterRow768 9 kt0 col0.2 fullLow 0 10 = true := by decide +kernel
theorem row0_11 : checkCenterRow768 9 kt0 col0.2 fullLow 0 11 = true := by decide +kernel
theorem row0_12 : checkCenterRow768 9 kt0 col0.2 fullLow 0 12 = true := by decide +kernel
theorem row0_13 : checkCenterRow768 9 kt0 col0.2 fullLow 0 13 = true := by decide +kernel
theorem row0_14 : checkCenterRow768 9 kt0 col0.2 fullLow 0 14 = true := by decide +kernel
theorem row0_15 : checkCenterRow768 9 kt0 col0.2 fullLow 0 15 = true := by decide +kernel
theorem row0_16 : checkCenterRow768 9 kt0 col0.2 fullLow 0 16 = true := by decide +kernel
theorem row0_17 : checkCenterRow768 9 kt0 col0.2 fullLow 0 17 = true := by decide +kernel
theorem row0_18 : checkCenterRow768 9 kt0 col0.2 fullLow 0 18 = true := by decide +kernel
theorem row0_19 : checkCenterRow768 9 kt0 col0.2 fullLow 0 19 = true := by decide +kernel
theorem row0_20 : checkCenterRow768 9 kt0 col0.2 fullLow 0 20 = true := by decide +kernel
theorem row0_21 : checkCenterRow768 9 kt0 col0.2 fullLow 0 21 = true := by decide +kernel
theorem row0_22 : checkCenterRow768 9 kt0 col0.2 fullLow 0 22 = true := by decide +kernel
theorem row0_23 : checkCenterRow768 9 kt0 col0.2 fullLow 0 23 = true := by decide +kernel
theorem row0_24 : checkCenterRow768 9 kt0 col0.2 fullLow 0 24 = true := by decide +kernel
theorem row0_25 : checkCenterRow768 9 kt0 col0.2 fullLow 0 25 = true := by decide +kernel
theorem row0_26 : checkCenterRow768 9 kt0 col0.2 fullLow 0 26 = true := by decide +kernel
theorem row0_27 : checkCenterRow768 9 kt0 col0.2 fullLow 0 27 = true := by decide +kernel
theorem row0_28 : checkCenterRow768 9 kt0 col0.2 fullLow 0 28 = true := by decide +kernel

theorem row0_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 9 kt0 col0.2 fullLow 0 k = true := by
  interval_cases k
  · exact row0_0
  · exact row0_1
  · exact row0_2
  · exact row0_3
  · exact row0_4
  · exact row0_5
  · exact row0_6
  · exact row0_7
  · exact row0_8
  · exact row0_9
  · exact row0_10
  · exact row0_11
  · exact row0_12
  · exact row0_13
  · exact row0_14
  · exact row0_15
  · exact row0_16
  · exact row0_17
  · exact row0_18
  · exact row0_19
  · exact row0_20
  · exact row0_21
  · exact row0_22
  · exact row0_23
  · exact row0_24
  · exact row0_25
  · exact row0_26
  · exact row0_27
  · exact row0_28

/-- Full base-`2 ^ 768` survivor certificate for shape `0`. -/
theorem collapsedRows768_0 :
    checkCollapsedRows768 9 kt0
      (collapsePlane 9 kt0 (planeSide 0) Uniform2754.Small.Packed.Dense.S0.data)
      fullLow 0 = true :=
  collapsedRows768_of_parts wf0_ok col0_ok row0_all

noncomputable section

/-- Exact template equality `Spill.template 0 k m i = fullLow 0 k m i` for all `k + m ≤ 28`, `i ≤ k + m`. -/
theorem fullLow_template_eq_0 {k m : ℕ} (hk : k + m ≤ 28) {i : ℕ} (hi : i ≤ k + m) :
    Reentry.ChainBins.Spill.template 0 k m i = fullLow 0 k m i :=
  template_eq_of_collapsedRows768 (by norm_num : 0 < 6)
    Reentry.ChainBins.Spill.plane0 collapsedRows768_0 hk hi

end
end Uniform2754.ChainDetailed.Product
