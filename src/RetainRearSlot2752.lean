import RetainRearScale2752
import RetainCookBands2752
import RetainRearInvoice2752
import RetainRearProgram2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open Finset Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide.History2754 (catalogue ceilingDepth floorDue)
open Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.RearGeometry2752
open RetainRearFields2752 (levels entry)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

abbrev RearOp := Finset Wide.Ticket → NOp

def Agrees (q w : ℕ) (big : Bool) (V : RearOp) :=
  ∀ (d : Fin 4) (J j : ℕ), J ≤ 8 → j < J →
    V (atBand d J j) = WarmRep2752.Inc (RetainRearFields2752.mode q big) (entry q w d.val J j)

theorem agreesLow (q : ℕ) (big : Bool) : Agrees q 2 big (lateI q big) :=
  fun d J j hu hj => lowPush (occupied d J j hu hj) (scaled d J j hu hj q 2) q big

theorem agreesHigh (q : ℕ) (big : Bool) : Agrees q 4 big (Shift.lateI4 q big) :=
  fun d J j hu hj => highPush (occupied d J j hu hj) (scaled d J j hu hj q 4) q big

theorem slotAligned (q w : ℕ) (big : Bool) (V : RearOp) (ok : Agrees q w big V)
    (M : Finset Wide.Ticket → Op) (d : Fin 4) (J : ℕ) (hu : J ≤ 8) :
    Aligned (basket J (catalogue d J) ((program q 0).late d) M)
      (fun v => V (Draws.supportedAt J (catalogue d J) v))
      (RetainRearFields2752.mode q big) (Draws.ceiling J (catalogue d J)) (levels q w d.val J) := by
  apply aligned J q (8+d.val) _ M _ _ _ (levels_order q w d.val J hu) (levels_mem q w d J hu)
  · intro f hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    simp only [RetainRearFields2752.entry]
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    exact ok d J j hu (List.mem_range.mp hj)

theorem slot_eq (q z w n : ℕ) (big : Bool) (V : RearOp) (ok : Agrees q w big V)
    (M : Finset Wide.Ticket → Op) (d : Fin 4) (E : Tickets) (hn : n ≤ q) :
    cook (basket (ceilingDepth d) (catalogue d (ceilingDepth d)) ((program q 0).late d) M)
      (fun v => V (Draws.supportedAt (ceilingDepth d) (catalogue d (ceilingDepth d)) v))
      E (program q 0).fuel8 (Draws.ceiling (ceilingDepth d) (catalogue d (ceilingDepth d)))
      (floorDue q z d n) = RetainRearFields2752.slot q z w n big d E := by
  have hu : ceilingDepth d ≤ 8 := by unfold ceilingDepth; split <;> omega
  have depth : RetainRearFields2752.depth d.val = ceilingDepth d := by
    unfold RetainRearFields2752.depth ceilingDepth
    split <;> split <;> omega
  rw [RearInvoice2752.root_eq _ _ _ _ hn, RetainRearFields2752.slot, depth]
  exact cook_eq _ _ _ E _ _ _ (slotAligned q w big V ok M d _ hu) _
    (WarmCaps2752.invoice_le ..)

theorem fold_eq (q z w n : ℕ) (big : Bool) (V : RearOp) (ok : Agrees q w big V)
    (M : Finset Wide.Ticket → Op) (ds : List (Fin 4)) (hn : n ≤ q) :
    iLayer ceilingDepth (fun i => floorDue q z i n) (program q 0).late (program q 0).fuel8
      M V oneTicket ds = RetainRearFields2752.fold q z w n big ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [iLayer, RetainRearFields2752.fold, ih]
    exact slot_eq q z w n big V ok M d _ hn

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
