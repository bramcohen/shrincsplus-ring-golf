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

theorem row3_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 11 kt3 col3.2 fullLow 3 k = true :=
  lt_s1 (lt_s1 (lt_s1 (lt_s1 (lt_s1 (lt_s8 (lt_s8 (lt_s8 lt_zero))))))) k hk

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
