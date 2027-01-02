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

theorem row0_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 9 kt0 col0.2 fullLow 0 k = true :=
  lt_s1 (lt_s1 (lt_s1 (lt_s1 (lt_s1 (lt_s8 (lt_s8 (lt_s8 lt_zero))))))) k hk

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
