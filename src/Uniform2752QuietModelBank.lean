import Uniform2752QuietHGV
import Uniform2752FinalPGuardSupported
import Uniform2752FinalPModelRecurV2

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
noncomputable section

set_option maxHeartbeats 1200000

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

def bankG (q : ℕ) (s : Mix.State) (r : ℕ) : ℚ :=
  (CellCommon.guardNumWith q (CellCommon.buildGuardFeeBank q) s r : ℚ) / CellCommon.guardDen q s

theorem bankG_nonneg (q : ℕ) (s : Mix.State) (r : ℕ) : 0 ≤ bankG q s r := by
  unfold bankG
  positivity

theorem modelRecurV2_bank (k : Fin 3) (q : ℕ) (Oe : ExactOffers) (hO : OffersOK q Oe) :
    Model q (roundOffers Oe) (bankG q) (CstPhysV2 k q Oe) :=
  modelRecurV2 k q Oe hO (bankG q) (fun s _ r _ => bankG_nonneg q s r)
    (hGV2_final k q (bankG q) (fun s _ r _ => le_rfl))

end
end Uniform2754.ChainDetailed.Product
