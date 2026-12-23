import Uniform2754LightBasketDepth
import Uniform2754ChainWarmProofTraceLagHornerMenuStack

/-! UNTESTED. Row sizes through 28 use the scalar schedule even
when a menu spans 510 price units. Only occupied levels count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

namespace MenuDP.BatchMenu.Scalar.Direct.General

def stack28 (q L B : ℕ) (J due slot : Fin 4 → ℕ) (M : Finset Wide.Ticket → Op)
    (V : TicketRates) : List (Fin 4) → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | i::l, n =>
    if n > 28 then stack q L J due slot M V (i::l) n B else
    let C := catalogue i (J i)
    let inside := stack28 q L B J due slot M V l
    let F := fun h b => fee L B (V (supportedAt (J i) C h) b)
    basketValue q (slot i) (J i) C F inside n (due i)

def Enough (J : Fin 4 → ℕ) := ∀ i, levelsUsed (J i) (catalogue i (J i)) + 28 < 521

theorem stack28_eq (q L B : ℕ) (J due slot : Fin 4 → ℕ)
    (M : Finset Wide.Ticket → Op) (V : TicketRates) (l : List (Fin 4))
    (n : ℕ) (hc : Enough J) :
    stack q L J due slot M V l n B = stack28 q L B J due slot M V l n := by
  induction l generalizing n with
  | nil => rfl
  | cons i l ih =>
    rw [stack28]
    split
    · rfl
    let C := catalogue i (J i)
    let w := stack q L J due slot M V l
    let A := stack28 q L B J due slot M V l
    have eq (k : ℕ) : w k B = A k := ih k
    rw [stack, wordLayer]
    exact basket_depth L B q (slot i) (J i) C M (fun h => V (supportedAt (J i) C h))
      w _ A (fun _ _ => rfl) eq (due i) n (by have := hc i; unfold C; omega)

theorem early_enough : Enough (fun _ => 8) := by
  unfold Enough
  decide +kernel

theorem late_enough : Enough ceilingDepth := by
  unfold Enough
  decide +kernel

#print axioms stack28_eq
#print axioms early_enough
#print axioms late_enough
end MenuDP.BatchMenu.Scalar.Direct.General
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
