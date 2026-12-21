import Uniform2754ChainLateProofDpRouteMask
import Uniform2754ChainLateProofDpRouteLive
import Uniform2754ChainLateProofDpResolution
import Uniform2754ChainLateProofDpChoices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

def Action.nextLive (S J : Finset (Fin n)) (act : Action n) :=
  S ∪ J ∪ act.joiners

def Action.extraLive : Action n → ℕ
  | .single _ center hit => if center ∧ ¬hit then 1 else 0
  | _ => 0

theorem Action.joiners_card (act : Action n) : act.joiners.card = act.extraLive := by
  cases act with
  | single i c h => cases c <;> cases h <;> simp [joiners,extraLive]
  | _ => simp [joiners,extraLive]

variable {d : Fin j} {act : Action n} {pend : Bool} {m : ℕ} {S J : Finset (Fin n)}

theorem resolved_live (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    (res : Resolution k x y a d.val pend m J)
    (survive : S = retained k x y a d.val ∩ retained k x y a (d.val+1)) :
    act.nextLive S J = retained k x y a (d.val+1) := by
  rw [Action.nextLive,survive,←res.joins]
  exact (takes_live plan h).symm

theorem resolved_size (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    (res : Resolution k x y a d.val pend m J)
    (survive : S = retained k x y a d.val ∩ retained k x y a (d.val+1)) :
    (retained k x y a (d.val+1)).card = joined S.card m + act.extraLive := by
  have old : Disjoint S J := by
    rw [survive,←res.joins]
    exact disjoint_left.mpr fun i mi mj =>
      (mem_filter.mp (pending_subset plan _ (mem_inter.mp mj).1)).2.2 (mem_inter.mp mi).1
  have new : Disjoint (S ∪ J) act.joiners := by
    rw [survive,←res.joins,←takes_joiners plan h,←takes_fresh h]
    apply disjoint_left.mpr
    intro i hit jo
    obtain ⟨started,off⟩ := mem_sdiff.mp (mem_inter.mp jo).1
    rcases mem_union.mp hit with l|p
    · exact (mem_filter.mp started).2.2 (mem_inter.mp l).1
    · exact off (mem_inter.mp p).1
  rw [←resolved_live plan h res survive,Action.nextLive,card_union_of_disjoint new,
    card_union_of_disjoint old,res.size,Action.joiners_card,joined]

#print axioms resolved_size
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
