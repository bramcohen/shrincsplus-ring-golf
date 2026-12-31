import Uniform2752ProductLeast

namespace Uniform2754.ChainDetailed.Product.Generated
open Short2755.Primary.RootGame Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2752ProductBanks Uniform2752ProductScalarFold
open Uniform2752ProductFold (quota_ok)
set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable def cell (k : Fin 3) (i : Fin 28)
    (hk : k.val = 0 ∨ k.val = 1) (lo : 2 ≤ i.val + 1) :
    Reentry.CellDataC k i :=
  StepsR.Narrow.cellDataC_of_exactCell k i hk lo i.isLt low_ok
    (generated_ok low (i.val+1) (Event.width k) (Reentry.widthOK k))
    (quota_ok k (i.val+1) lo i.isLt)
    (page (roundOffers (O (i.val+1) (Event.width k))) (G (i.val+1)))
    (O (i.val+1) (Event.width k)) (valid _ _) (G (i.val+1))
    (receipt _ _) (guard_eq _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

theorem bounds (k : Fin 3) (i : Fin 28)
    (hk : k.val = 0 ∨ k.val = 1) (lo : 2 ≤ i.val + 1) :
    let D := cell k i hk lo
    Reentry.tableRead Load.linearFee k i ≤ Reentry.repairRate k i + Load.unitCap k * D.meanRoot ∧
    Reentry.tableRead Draw2754P.trueDirectFee k i ≤
      Reentry.repairRate k i + Load.unitCap k * D.feeRoot ∧
    Reentry.rd k i Draw2754P.ordDiag ≤ Load.unitCap k * D.diagRoot :=
  StepsR.Narrow.cellBounds_of_exactCell k i hk lo i.isLt low_ok
    (generated_ok low (i.val+1) (Event.width k) (Reentry.widthOK k))
    (quota_ok k (i.val+1) lo i.isLt)
    (page (roundOffers (O (i.val+1) (Event.width k))) (G (i.val+1)))
    (O (i.val+1) (Event.width k)) (valid _ _) (G (i.val+1))
    (receipt _ _) (guard_eq _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

#print axioms cell
#print axioms bounds
end Uniform2754.ChainDetailed.Product.Generated
