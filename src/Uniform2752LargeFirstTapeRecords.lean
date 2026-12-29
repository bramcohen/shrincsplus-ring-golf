import Uniform2752LargeFirstTapeTicket
import Uniform2752LargeFirstForcedTurn
import Uniform2752LargeFirstFrontWeight

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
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
#print axioms Refresh.recover_mask
#print axioms Refresh.recover_active
#print axioms Refresh.recover_fresh
#print axioms Refresh.recover_turn
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
