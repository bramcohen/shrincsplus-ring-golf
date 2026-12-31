import Uniform2752QuietHGV
import Uniform2752FinalPGuardBank
import Uniform2752FinalPProductStore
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
#print axioms hGV2_final
end
end Uniform2754.ChainDetailed.Product
