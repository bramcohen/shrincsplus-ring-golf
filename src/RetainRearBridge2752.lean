import RetainRearSelect2752
import RetainRearSlot2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide.History2754 (floorDue ceilingDepth)
open RetainRearFields2752 (positions)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def ticketFold (q z : ℕ) (M : Finset Wide.Ticket → Op) (V : RearOp) (n : ℕ) :=
  iLayer ceilingDepth (fun i => floorDue q z i n) (program q 0).late (program q 0).fuel8 M V oneTicket

private theorem count_le (q h : ℕ) (hh : h ≤ q) (xs : List (Fin 4)) :
    RetainRearFields2752.count q h xs ≤ q := by
  cases xs with
  | nil => exact le_rfl
  | cons i xs =>
    cases xs with
    | nil => rw [RetainRearFields2752.count]; split <;> omega
    | cons => exact le_rfl

theorem selection (q z w h v : ℕ) (big : Bool) (V : RearOp) (ok : Agrees q w big V)
    (M : Finset Wide.Ticket → Op) (hh : h ≤ q) :
    selectRows q h v (ticketFold q z M V) = RetainRearFields2752.rows q z w h v big := by
  rw [select_eq, RetainRearFields2752.rows]
  exact fold_eq q z w _ big V ok M _ (count_le q h hh (positions v))

theorem rearTwo (q h v : ℕ) (big : Bool) (hh : h ≤ q) :
    finalRows q h (LightMaskList.maskOf v) big =
      RetainRearFields2752.rows q (Ordinary2754.cap q) 2 h v big := by
  rw [← selection q _ 2 h v big _ (agreesLow q big) (MenuDP.later q big) hh]
  unfold finalRows selectRows
  dsimp only
  cases Wide.History2754.firstLoss (fun i => i ∈ LightMaskList.maskOf v) [0,1,2,3] <;> rfl

theorem rearFour (q h v : ℕ) (big : Bool) (hh : h ≤ q) :
    Shift.finalRows4 q h (LightMaskList.maskOf v) big =
      RetainRearFields2752.rows q (Ordinary2754.cap q) 4 h v big := by
  rw [← selection q _ 4 h v big _ (agreesHigh q big) (Shift.later4 q big) hh]
  unfold Shift.finalRows4 selectRows
  dsimp only
  cases Wide.History2754.firstLoss (fun i => i ∈ LightMaskList.maskOf v) [0,1,2,3] <;> rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
