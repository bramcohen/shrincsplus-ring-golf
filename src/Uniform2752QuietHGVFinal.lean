import Uniform2752QuietHGV
import Uniform2752FinalPGuardSupported

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): `hGV2` and the terminal `CstPhysV2` bound from the guard bank alone.
Statement first. `hGV2_final`: for `k`, `q`, `G : Mix.State → ℕ → ℚ` with, for every supported `s` and `r ≤ 48`,
`guardNumWith q (buildGuardFeeBank q) s r / guardDen q s ≤ G s r`, every valid witness `w : WitnessV2 k q 11` of a supported `s`
satisfies the `hGV2` inequality of `cstPhysV2_term` (the range `s.k ≤ min q 8` is `Supported.k_le`).
`cstPhysV2_of_bank`: with also `0 ≤ G s r` on supported states and any `Oexact : ExactOffers`,
`CstPhysV2 k q Oexact 11 s r ≤ G s r` for every supported `s` and `r ≤ 48`.
`cstPhysV2_bank`: with `G s r = guardNumWith q (buildGuardFeeBank q) s r / guardDen q s`, `CstPhysV2 k q Oexact 11 s r ≤ G s r` for every supported `s` and `r ≤ 48`, with no further hypothesis.
The hypotheses are jointly satisfiable (take `G s r` large). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

theorem hGV2_final (k : Fin 3) (q : ℕ) (G : Mix.State → ℕ → ℚ)
    (hbank : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 →
      (CellCommon.guardNumWith q (CellCommon.buildGuardFeeBank q) s r : ℚ) /
        CellCommon.guardDen q s ≤ G s r) :
    ∀ s, Supported q 11 s → ∀ r, r ≤ 48 →
      ∀ w : WitnessV2 k q 11, validWitnessV2 k q 11 s w →
        (2 : ℚ) ^ 40 * rho ^ witnessNPend w *
          (∑ a ∈ witnessSupport k w, (Reentry.guardLaw (Fin q)).ev (fun c =>
            Moment.fee (laneTheta q s.k r)
              ((Reentry.guardData (Reentry.routeOf k ∘ a)).g (Reentry.coreWord k w.1) c))) ≤
          (witnessDen k w : ℚ) * G s r :=
  hGV2_of_bank k q G (fun s hs => hs.k_le) hbank

theorem cstPhysV2_of_bank (k : Fin 3) (q : ℕ) (Oexact : ExactOffers) (G : Mix.State → ℕ → ℚ)
    (hG0 : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → 0 ≤ G s r)
    (hbank : ∀ s, Supported q 11 s → ∀ r, r ≤ 48 →
      (CellCommon.guardNumWith q (CellCommon.buildGuardFeeBank q) s r : ℚ) /
        CellCommon.guardDen q s ≤ G s r) :
    ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → CstPhysV2 k q Oexact 11 s r ≤ G s r :=
  cstPhysV2_term k q Oexact G hG0 (hGV2_final k q G hbank)

/-- The terminal bound with `G` fixed to the bank expression: no `hGV2`, no bank hypothesis. -/
theorem cstPhysV2_bank (k : Fin 3) (q : ℕ) (Oexact : ExactOffers) :
    ∀ s, Supported q 11 s → ∀ r, r ≤ 48 → CstPhysV2 k q Oexact 11 s r ≤
      (CellCommon.guardNumWith q (CellCommon.buildGuardFeeBank q) s r : ℚ) /
        CellCommon.guardDen q s :=
  cstPhysV2_of_bank k q Oexact
    (fun s r => (CellCommon.guardNumWith q (CellCommon.buildGuardFeeBank q) s r : ℚ) /
      CellCommon.guardDen q s)
    (fun s _ r _ => by positivity) (fun s _ r _ => le_rfl)

#print axioms hGV2_final
#print axioms cstPhysV2_of_bank
#print axioms cstPhysV2_bank
end
end Uniform2754.ChainDetailed.Product
