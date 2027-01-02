import Uniform2752LargeSweepTapeDrop
import Alias29ContactsDraw
import Uniform2752LargeFirstForcedTurn
import Uniform2752LargeFirstFrontWeight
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
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Paths Batch Ordering Donor
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def tapeBucket (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (u : Pool (Option (Fin q)) Ranks) : Bucket q :=
  fun l => tapeTicket k r (v l) (u (some l))

theorem rerank_self (k : Fin 3) (x : Ticket) (v : Vector11)
    (eq : (Paths.splitRanks x.2).1 = v) : rerank k x v = x := by
  apply (draw k).injective
  rw [draw_rerank]
  exact Prod.ext rfl (Prod.ext eq.symm rfl)

theorem recover_mask (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (u : Pool (Option (Fin q)) Ranks) :
    tapeMask (bundle45 k v) (Event.path k r) u =
      rawMask (unpaid k (tapeBucket k r v u) (rerank k r (u none))) := by
  have stable : (fun l => rerank k (tapeBucket k r v u l) (u (some l))) = tapeBucket k r v u :=
    funext fun l => rerank_self k _ _ (tape_ticket_eq k r (v l) (u (some l))).2
  rw [mask_before k (tapeBucket k r v u) r u (p := bundle45 k v)
    (fun l i hi => tape_ticket_site k r (v l) (u (some l)) i (by omega))
    (fun l i hi => tape_ticket_dir k r (v l) (u (some l)) i (by omega))]
  funext z
  have h := projected_eq k (tapeBucket k r v u) r u z
  rw [stable] at h
  exact h.symm

theorem recover_active (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (u : Pool (Option (Fin q)) Ranks) (z : Fin 11) (i : ℕ) (hi : i ≤ 4) :
    active k (tapeBucket k r v u) (rerank k r (u none)) z i =
      sameSite (bundle45 k v) (Event.path k r) z i := by
  ext l
  let s := 4*z.val+i
  have hs : s ≤ 44 := by unfold s;omega
  have A : l ∈ active k (tapeBucket k r v u) (rerank k r (u none)) z i ↔
      (Event.path k (tapeTicket k r (v l) (u (some l)))).site s =
        (Event.path k (rerank k r (u none))).site s :=
    mem_filter.trans (and_iff_right (mem_univ _))
  rw [A,site_rerank _ _ _ _ hs,← tape_ticket_site k r (v l) (u (some l)) s (by omega)]
  exact (show l ∈ sameSite (bundle45 k v) (Event.path k r) z i ↔
      (walk45 (width45 k) (v l)).site s = (Event.path k r).site s from
    mem_filter.trans (and_iff_right (mem_univ _))).symm

end Refresh
namespace Refresh
open Contacts Paths Batch Donor Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem recover_fresh (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (u : Pool (Option (Fin q)) Ranks) (z : Fin 11) :
    freshSet (active k (tapeBucket k r v u) (rerank k r (u none)) z) =
      freshSet (sameSite (bundle45 k v) (Event.path k r) z) := by
  unfold freshSet
  refine biUnion_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [recover_active _ _ _ _ _ _ (by omega),recover_active _ _ _ _ _ _ (by omega)]

theorem recover_turn (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (u : Pool (Option (Fin q)) Ranks) (z : Fin 11) :
    turn (active k (tapeBucket k r v u) (rerank k r (u none)) z) =
      turn (sameSite (bundle45 k v) (Event.path k r) z) := by
  funext l
  let C := active k (tapeBucket k r v u) (rerank k r (u none)) z
  by_cases h : l ∈ freshSet C
  · obtain ⟨inside,before⟩ := at_turn h
    let i := turn C l
    have eq := recover_active k r v u z
    have enter : l ∈ sameSite (bundle45 k v) (Event.path k r) z (i.val+1) := by
      rw [← eq _ (by omega)]
      exact inside
    have prior : l ∉ sameSite (bundle45 k v) (Event.path k r) z i.val := by
      rw [← eq _ (by omega)]
      exact before
    exact (unique_turn _ (BoundaryFrame.same_run _ _ _) i enter prior).1.symm
  have hn : l ∉ freshSet (sameSite (bundle45 k v) (Event.path k r) z) := by
    rw [← recover_fresh k r v u z]
    exact h
  change turn C l = _
  rw [turn,dif_neg h,turn,dif_neg hn]

end Refresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
