import Uniform2752FinalPInterval
import Uniform2754DrawPDigest

/-! Statement and proofs; built by the lead before landing.

The 2,752 scan point as a `DigestP.Point`: `point2752 = ⟨197, _, 75723, _⟩`, so `K = 29 * 197 = 5713` and
`limit = K * T = 432605499 ≤ 12896 * 33546 = 432609216` (the `fit` field, by `decide`). It satisfies
`Interval.InScanH 5713` (`Klo = 4379 ≤ 5713 ≤ 5713`), also by `decide`.

Hypotheses: none. Joint satisfiability: the point is a closed literal. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
open _root_.Alias29.U2754.DigestP

/-- The scan point of the 2,752 route. -/
def point2752 : Point := ⟨197, by decide, 75723, by decide⟩

theorem point2752_K : point2752.K = 5713 := by decide

theorem point2752_limit : point2752.limit = 432605499 := by decide

theorem point2752_inScan : InScanH 5713 point2752 :=
  ⟨by decide, by decide⟩

#print axioms point2752_K
#print axioms point2752_limit
#print axioms point2752_inScan
end Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
