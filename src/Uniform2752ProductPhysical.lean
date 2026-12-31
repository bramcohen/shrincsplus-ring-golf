import Uniform2752ProductRankPaid
import Uniform2752ProductBanks
import Uniform2752FinalPProductStepsR8N
import Uniform2752QuietModelBank

namespace Uniform2754.ChainDetailed.Product.Generated
open Uniform2754.ChainCompact Short2755.Primary.RootGame
open Short2755.Primary.RateAudit Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2752ProductBanks Uniform2752ProductScalarFold
open Uniform2752ProductFold (row quota_ok)
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

def fees (q : Nat) := NatBank.build (expand q (vector q)) 12 0 1
def G (q : Nat) (s : Mix.State) (r : Nat) : ℚ :=
  (guardNumWith q (fees q) s r : ℚ) / guardDen q s
def rad (q u : Nat) := radii low (stack low q u 11) u
def O (q u : Nat) := exactOffersOf q u (rad q u) (row u q) sharedEBank

theorem guard_eq (q : Nat) : G q = bankG q := by
  funext s r
  unfold G fees bankG
  rw [bank_eq]

theorem terminal (k : Fin 3) (q : Nat) :
    ∀ s, Supported q 11 s → ∀ r, r ≤ 48 →
      CstPhysV2 k q (O q (Event.width k)) 11 s r ≤ G q s r := by
  rw [guard_eq]
  exact cstPhysV2_bank k q _

theorem physical (k : Fin 3) (q : Nat) (h : OffersOK q (O q (Event.width k))) :
    Model q (roundOffers (O q (Event.width k))) (G q)
      (CstPhysV2 k q (O q (Event.width k))) := by
  rw [guard_eq]
  exact modelRecurV2_bank k q _ h

theorem entry {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : Nat} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (j : Fin q) (hj : j.val < 8) {r : Nat} (hr : r ≤ 48) :
    Reentry.fee1 (nuLawProd k q (j.val + 1)) (Reentry.ZProd k q)
      (Reentry.Th (CellCommon.t16Of k) r) ≤
    Load.unitCap k * (CellCommon.scRoot (Event.width k) q j *
      CstPhysV2 k q (O q (Event.width k)) 0 (CellCommon.rsRoot j) r) :=
  StepsR.Narrow.rootCost_of_exactOffersOf hk hq2 hq28 low_ok
    (generated_ok low q (Event.width k) (Reentry.widthOK k))
    (quota_ok k q hq2 hq28) j hj hr

#print axioms guard_eq
#print axioms terminal
#print axioms physical
#print axioms entry
end
end Uniform2754.ChainDetailed.Product.Generated
