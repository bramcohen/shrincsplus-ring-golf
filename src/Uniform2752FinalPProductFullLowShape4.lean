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

theorem row4_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 12 kt4 col4.2 fullLow 4 k = true :=
  lt_s1 (lt_s1 (lt_s1 (lt_s1 (lt_s1 (lt_s8 (lt_s8 (lt_s8 lt_zero))))))) k hk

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
