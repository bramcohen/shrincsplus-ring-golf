import Uniform2752LargeFirstRefresh
import Alias29ContactsDraw

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Refresh
open Contacts Paths Batch Ordering
open _root_.Alias29.Digest (Ticket)

def rerank (k : Fin 3) (x : Ticket) (v : Vector11) :=
  (draw k).symm ((draw k x).1,v,(draw k x).2.2)

theorem draw_rerank (k : Fin 3) (x : Ticket) (v : Vector11) :
    draw k (rerank k x v) = ((draw k x).1,v,(draw k x).2.2) :=
  (draw k).apply_symm_apply _

theorem rank_rerank (k : Fin 3) (x : Ticket) (v : Vector11) :
    (Paths.splitRanks (rerank k x v).2).1 = v :=
  congrArg (fun y => y.2.1) (draw_rerank k x v)

theorem same_core (k : Fin 3) (x : Ticket) (v : Vector11) :
    (draw k (rerank k x v)).1 = (draw k x).1 := by rw [draw_rerank]

theorem site_rerank (k : Fin 3) (x : Ticket) (v : Vector11) (i : ℕ) (hi : i ≤ 44) :
    (Event.path k (rerank k x v)).site i = (Event.path k x).site i := by
  rw [← drawSite k _ i hi,← drawSite k x i hi,same_core]

theorem dir_rerank (k : Fin 3) (x : Ticket) (v : Vector11) (i : ℕ) (hi : i < 44) :
    (Event.path k (rerank k x v)).dir i = (Event.path k x).dir i := by
  change Event.turn (rerank k x v) i = Event.turn x i
  rw [← sameDir k _ i hi,← sameDir k x i hi,same_core]

theorem end_rerank (k : Fin 3) (x : Ticket) (v : Vector11) :
    Event.terminal k (rerank k x v) = Event.terminal k x := by
  rw [← sameEnd k (rerank k x v),← sameEnd k x,draw_rerank]

variable {q : ℕ}

theorem active_rerank (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11)
    (w : Pool (Option (Fin q)) Ranks) (i : ℕ) (hi : i ≤ 4) :
    SweepMatrix.active k (fun l => rerank k (a l) (w (some l))) (rerank k r (w none)) z i =
      SweepMatrix.active k a r z i := by
  ext l
  have mem (u : Bucket q) (x : Ticket) : l ∈ SweepMatrix.active k u x z i ↔
      (Event.path k (u l)).site (4*z.val+i) = (Event.path k x).site (4*z.val+i) :=
    mem_filter.trans (and_iff_right (mem_univ _))
  rw [mem,mem]
  rw [site_rerank _ _ _ _ (by omega),site_rerank _ r _ _ (by omega)]

theorem participants_rerank (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11)
    (w : Pool (Option (Fin q)) Ranks) :
    participants k (fun l => rerank k (a l) (w (some l))) (rerank k r (w none)) z =
      participants k a r z := by
  unfold participants carrier freshSet
  rw [active_rerank k a r z w 0 (by decide)]
  refine congrArg (_ ∪ ·) (biUnion_congr rfl fun i hi => ?_)
  have := mem_range.mp hi
  rw [active_rerank k a r z w (i+1) (by omega),active_rerank k a r z w i (by omega)]

end Refresh

namespace Refresh
open Contacts Paths Batch Ordering
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def projected (k : Fin 3) (a : Bucket q) (r : Ticket)
    (w : Slice (Group (participants k a r)) Ranks) (z : Fin 11) :=
  Rank.allMiss (fun l : ↥(participants k a r z) => Rank.centered k z r (a l.val))
    (fun l => Rank.following k z r (a l.val)) (Rank.digitsAt z (w z none))
    (fun l => Rank.digitsAt z (w z (some l)))

theorem projected_eq (k : Fin 3) (a : Bucket q) (r : Ticket)
    (v : Pool (Option (Fin q)) Ranks) (z : Fin 11) :
    rawMask (unpaid k (fun l => rerank k (a l) (v (some l))) (rerank k r (v none))) z =
      projected k a r (select (label (participants k a r)) v) z := by
  have cen (x : Ticket) (d : Vector11) :
      Rank.centered k z (rerank k r (v none)) (rerank k x d) = Rank.centered k z r x := by
    funext i
    unfold Rank.centered
    rw [site_rerank _ _ _ _ (by omega),site_rerank _ _ _ _ (by omega)]
  have fol (x : Ticket) (d : Vector11) :
      Rank.following k z (rerank k r (v none)) (rerank k x d) = Rank.following k z r x := by
    funext i
    unfold Rank.following
    rw [dir_rerank _ _ _ _ (by omega),dir_rerank _ _ _ _ (by omega)]
  rw [Rank.ticket_mask]
  ext i
  rw [Rank.mem_all,projected,Rank.mem_all]
  simp only [Function.comp_apply,cen,fol,Rank.ticketDigits,rank_rerank,select,label,
    Option.map_none,Option.map_some]
  constructor
  · exact fun h l => h l.val
  · intro h l
    by_cases mem : l ∈ participants k a r z
    · exact h ⟨l,mem⟩
    · exact mem_filter.mpr ⟨mem_univ _,fun c =>
        (mem (contains (SweepMatrix.active k a r z) (show i.val ≤ 4 by omega)
          (mem_filter.mpr ⟨mem_univ _,c⟩))).elim⟩

end Refresh

namespace Refresh
open Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)

/-- With owners, directions and terminal columns fixed, integrate every
function of all eleven physical unpaid masks using just the rank words
of participants and one target per block. -/
theorem average_masks {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)
    (F : (Fin 11 → Miss) → ℚ) :
    (∑ v : Pool (Option (Fin q)) Ranks,
      F (rawMask (unpaid k (fun l => rerank k (a l) (v (some l))) (rerank k r (v none))))) *
      ((∏ z : Fin 11, Paths.radix z.val ^ (incoming (MiddleBand.physical k q) a r z +
        arrivals11 (MiddleBand.physical k q) a r z + 1) : ℕ) : ℚ) =
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ w, F (projected k a r w) := by
  refine Eq.trans ?_ (rank_average k a r (fun w => F (projected k a r w)))
  refine congrArg (· * ((∏ z : Fin 11, Paths.radix z.val ^
    (incoming (MiddleBand.physical k q) a r z +
      arrivals11 (MiddleBand.physical k q) a r z + 1) : ℕ) : ℚ)) ?_
  exact sum_congr rfl fun v _ => congrArg F (funext (projected_eq k a r v))

end Refresh

#print axioms Refresh.end_rerank
#print axioms Refresh.participants_rerank
#print axioms Refresh.projected_eq
#print axioms Refresh.average_masks
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
