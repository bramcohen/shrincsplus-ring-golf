import Uniform2752FinalPProductFullLowDefs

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

theorem row2_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 10 kt2 col2.2 fullLow 2 k = true :=
  lt_s1 (lt_s1 (lt_s1 (lt_s1 (lt_s1 (lt_s8 (lt_s8 (lt_s8 lt_zero))))))) k hk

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

end
end Uniform2754.ChainDetailed.Product
