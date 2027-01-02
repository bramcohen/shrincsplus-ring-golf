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

theorem row5_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 11 kt5 col5.2 fullLow 5 k = true :=
  lt_s1 (lt_s1 (lt_s1 (lt_s1 (lt_s1 (lt_s8 (lt_s8 (lt_s8 lt_zero))))))) k hk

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
