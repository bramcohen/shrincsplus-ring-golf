import Uniform2752FinalPProductFullLowShape0
import Uniform2752FinalPProductFullLowShape1
import Uniform2752FinalPProductFullLowShape2
import Uniform2752FinalPProductFullLowShape3
import Uniform2752FinalPProductFullLowShape4
import Uniform2752FinalPProductFullLowShape5

/-!
Statement and proofs; built by the lead before landing.

Statement first. Master full-rank template theorems `fullLow_template_eq` and `fullLow_template_le`
unifying shapes `0..5` across all 2,204 `(s, k', m)` rows (`s < 6`, `k' + m ≤ 28`, `i ≤ k' + m`).
Namespace `Uniform2754.ChainDetailed.Product`.
Status of pieces: all declarations in this module are status (a) (zero open inputs).
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Uniform2754.ChainDetailed.Product

open Short2755.Primary.RootGame.Alias29
noncomputable section

/-- Exact equality `Spill.template s k' m i = fullLow s k' m i` for all `s < 6`, `k' + m ≤ 28`, `i ≤ k' + m`. -/
theorem fullLow_template_eq (s : ℕ) (hs : s < 6) (k' m : ℕ) (hk : k' + m ≤ 28)
    (i : ℕ) (hi : i ≤ k' + m) :
    Reentry.ChainBins.Spill.template s k' m i = fullLow s k' m i := by
  interval_cases s
  · exact fullLow_template_eq_0 hk hi
  · exact fullLow_template_eq_1 hk hi
  · exact fullLow_template_eq_2 hk hi
  · exact fullLow_template_eq_3 hk hi
  · exact fullLow_template_eq_4 hk hi
  · exact fullLow_template_eq_5 hk hi

/-- Upper-bound corollary `Spill.template s k' m i ≤ fullLow s k' m i` required by `fullRadius_of_cellScalar`
    and `scalarRootBound_of_cellScalar`. -/
theorem fullLow_template_le (s : ℕ) (hs : s < 6) (k' m : ℕ) (hk : k' + m ≤ 28)
    (i : ℕ) (hi : i ≤ k' + m) :
    Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i :=
  (fullLow_template_eq s hs k' m hk i hi).le

end
end Uniform2754.ChainDetailed.Product
