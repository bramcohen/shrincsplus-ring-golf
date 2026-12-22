import Uniform2754LightUpperTransition
import Uniform2754LightFittedLoad

/-! UNTESTED. Stop the stored chain one step before an interior
bill, then compare only the 96 marked fields of its target menu. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace FittedLoad

def upperTicket (F : FittedLoad) (t : Fin 28) (b : ℕ) (i : Fin 3) (data : ℕ → ℕ) :=
  let p := markedMenu (F.base i (6-b)) data
  (({ F.inputs t with menus := fun _ _ => p } : TicketInputs).bill t b i.val).2

theorem bill_le_upperTicket (F : FittedLoad) (t : Fin 28) (b : ℕ) (i : Fin 3)
    (lo : 0 < b) (hi : b < 6) (upper : Menu) (data : ℕ → ℕ)
    (prev : ∀ g j, (F.inputs t).menus i (5-b) g j ≤ upper g j)
    (ok : FitMenu.checkMarkedCaps (t.val+1)
      (1000 * advanceUnit (Event.width i) (b+1) (t.val+1) 1) (F.base i (6-b))
      (fun h w => 999 * FitMenu.sparsePass (Event.width i) (b+1) (t.val+1)
        upper h true w) data = true) :
    ((F.inputs t).bill t b i.val).2 ≤ F.upperTicket t b i data := by
  refine TicketInputs.bill_le_ticketUpper (F.inputs t) t b lo (by omega) i
    (markedMenu (F.base i (6-b)) data) ?_
  change TicketUpper (FitMenu.chain (Event.width i) (t.val+1) (F.base i) F.last (6-b)) _
  rw [show 6-b=5-b+1 by omega]
  refine FitMenu.chain_ticket_upper _ _ _ _ (5-b) upper data prev ?_
  rw [show 7-(5-b+1)=b+1 by omega, show 5-b+1=6-b by omega]
  exact ok

#print axioms bill_le_upperTicket
/-- The sixth bill does not require an upper predecessor. Only the
marked hits of the terminal fit enter its price. -/
theorem bill_six_le_upperTicket (F : FittedLoad) (t : Fin 28) (i : Fin 3)
    (data : ℕ → ℕ)
    (ok : FitMenu.checkMarkedCaps (t.val+1) (4000 * 2^144) (F.base i 0)
      (fun h w => F.last h w * H (t.val+1)) data = true) :
    ((F.inputs t).bill t 6 i.val).2 ≤ F.upperTicket t 6 i data := by
  refine TicketInputs.bill_le_ticketUpper (F.inputs t) t 6 (by decide) (by decide) i
    (markedMenu (F.base i 0) data) ?_
  change TicketUpper (FitMenu.chain (Event.width i) (t.val+1) (F.base i) F.last 0)
    (markedMenu (F.base i 0) data)
  rw [FitMenu.chain]
  exact FitMenu.markedCaps_upper _ _ _ _ _ ok

#print axioms bill_six_le_upperTicket
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
