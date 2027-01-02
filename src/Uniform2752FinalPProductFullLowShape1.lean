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

theorem row1_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 9 kt1 col1.2 fullLow 1 k = true :=
  lt_s1 (lt_s1 (lt_s1 (lt_s1 (lt_s1 (lt_s8 (lt_s8 (lt_s8 lt_zero))))))) k hk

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
