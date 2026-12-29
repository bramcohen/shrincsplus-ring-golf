import Uniform2752RetainSplit
import Uniform2752RetainWidthProduct

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Uniform2752.Retain
set_option autoImplicit false

/-- Clear the two free factors together with the corresponding root term.
    All widths use the same denominator. -/
theorem freePair_root_eq (k : Fin 3) (q r n e : ℕ) (h : n+e ≤ q-r) :
    ((q.choose r : ℚ) * ((Event.width k-1:ℕ):ℚ)^(q-r) / (Event.width k:ℚ)^q) *
      freeFactor k 1 (q-r) n * freeFactor k 2 (q-r-n) e =
    (widthNumerator (Event.width k) q r n e : ℚ) / 2^(6*q) := by
  rw [show (2:ℚ)^(6*q) = 64^q by rw [pow_mul, show (2:ℚ)^6=64 by norm_num]]
  simp only [freeFactor, eq_self_iff_true, true_or, or_true, if_true]
  exact width_product (Event.width k) q r n e (by fin_cases k <;> decide +kernel)
    (by fin_cases k <;> decide +kernel) h

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
