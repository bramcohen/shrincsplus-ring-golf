import Uniform2752QuietAssemble

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the coupled-pair card bound with the survivor link discharged.
Statement first. `coupledPairCard_eleven_proved`: for `CoupledPair4 k z 11 A B`,
`∑ p₄, |A p₄| * |B p₄| ≤ (39/40) * (Event.width k - 1) * 2^44 * 2^40`,
which is `coupledPairCard_eleven` (Uniform2752FinalPHistoryCardV2) at `quietSurvivorLink k`.
The hypotheses are jointly satisfiable (for example a single off-root helper pair). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths
open scoped Classical BigOperators NNRat
noncomputable section

theorem coupledPairCard_eleven_proved (k : Fin 3) (z : Reentry.Core k)
    (A B : Reentry.Prefix4 k → Finset (Reentry.Core k))
    (hC : CoupledPair4 k z 11 A B) :
    (∑ p₄ : Reentry.Prefix4 k, ((A p₄).card : ℚ≥0) * ((B p₄).card : ℚ≥0)) ≤
      (39 / 40 : ℚ≥0) * ((Event.width k - 1 : ℕ) : ℚ≥0) * (2 : ℚ≥0) ^ 44 * (2 : ℚ≥0) ^ 40 :=
  coupledPairCard_eleven k (quietSurvivorLink k) z A B hC

#print axioms coupledPairCard_eleven_proved
end
end Uniform2754.ChainDetailed.Product
