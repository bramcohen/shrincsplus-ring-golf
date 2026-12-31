import Uniform2752QuietHGVFinal
import Uniform2752FinalPModelRecurV2
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
noncomputable section
def bankG (q : ℕ) (s : Mix.State) (r : ℕ) : ℚ :=
 (CellCommon.guardNumWith q (CellCommon.buildGuardFeeBank q) s r : ℚ) / CellCommon.guardDen q s
theorem bankG_nonneg (q : ℕ) (s : Mix.State) (r : ℕ) : 0 ≤ bankG q s r := by
 unfold bankG
 positivity
theorem modelRecurV2_bank (k : Fin 3) (q : ℕ) (Oe : ExactOffers) (hO : OffersOK q Oe) :
  Model q (roundOffers Oe) (bankG q) (CstPhysV2 k q Oe) :=
 modelRecurV2 k q Oe hO (bankG q) (fun s _ r _ => bankG_nonneg q s r)
  (hGV2_final k q (bankG q) (fun s _ r _ => le_rfl))
#print axioms modelRecurV2_bank
end
end Uniform2754.ChainDetailed.Product
