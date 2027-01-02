import Uniform2752LargeSweepTapeDrop
import Alias29ContactsDraw

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 500000
namespace Refresh
open Contacts Paths Donor
open _root_.Alias29.Digest (Ticket)

/-- Fill only the fields not observed by a 45-step tape from the seed ticket. -/
def tapeTicket (k : Fin 3) (seed : Ticket) (t : Tape45 (Event.width k)) (v : Vector11) : Ticket :=
  (draw k).symm ((t.1,fun i => t.2 i.castSucc),v,
    (t.2 (Fin.last 44),(draw k seed).2.2.1.2),(draw k seed).2.2.2)

theorem tape_ticket_eq (k : Fin 3) (seed : Ticket) (t : Tape45 (Event.width k)) (v : Vector11) :
    tape45 k (tapeTicket k seed t v) = t ∧ (Paths.splitRanks (tapeTicket k seed t v).2).1 = v := by
  let x := tapeTicket k seed t v
  have h : draw k x = ((t.1,fun i => t.2 i.castSucc),v,
      (t.2 (Fin.last 44),(draw k seed).2.2.1.2),(draw k seed).2.2.2) :=
    (draw k).apply_symm_apply _
  refine ⟨Prod.ext (congrArg (fun y => y.1.1) h) ?_,congrArg (fun y => y.2.1) h⟩
  funext i
  by_cases hi : i.val < 44
  · exact congrArg (fun y => y.1.2 ⟨i.val,hi⟩) h
  have eq : i = Fin.last 44 := Fin.ext (by simp;omega)
  subst i
  exact congrArg (fun y => y.2.2.1.1) h

theorem tape_ticket_site (k : Fin 3) (seed : Ticket) (t : Tape45 (Event.width k))
    (v : Vector11) (s : ℕ) (hs : s ≤ 45) :
    (walk45 (width45 k) t).site s = (Event.path k (tapeTicket k seed t v)).site s := by
  have h := physical45 k (tapeTicket k seed t v) s hs
  rwa [(tape_ticket_eq k seed t v).1] at h

theorem tape_ticket_dir (k : Fin 3) (seed : Ticket) (t : Tape45 (Event.width k))
    (v : Vector11) (s : ℕ) (hs : s < 45) :
    (walk45 (width45 k) t).dir s = (Event.path k (tapeTicket k seed t v)).dir s := by
  exact (walk45_dir _ _ ⟨s,hs⟩).trans
    (congrArg (fun x => x.2 ⟨s,hs⟩) (tape_ticket_eq k seed t v).1.symm)

end Refresh

#print axioms Refresh.tape_ticket_eq
#print axioms Refresh.tape_ticket_site
#print axioms Refresh.tape_ticket_dir
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
