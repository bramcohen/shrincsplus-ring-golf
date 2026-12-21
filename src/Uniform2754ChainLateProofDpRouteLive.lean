import Uniform2754ChainLateProofDpRouteSets
import Uniform2754ChainLateProofDpDirectResult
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

def Action.joiners : Action n → Finset (Fin n)
  | .single i center hit => if center ∧ ¬hit then {i} else ∅
  | _ => ∅

variable {d : Fin j} {act : Action n}

theorem takes_joiners (plan : admissibleStops k x y a r) (h : takes k x y a d act) :
    act.newLanes ∩ retained k x y a (d.val+1) = act.joiners := by
  cases act with
  | idle => simp [Action.newLanes,Action.joiners]
  | duo q => simp [Action.newLanes,Action.joiners]
  | single i center hit =>
    obtain ⟨eq,m,same⟩ := h
    have obs := plan.1 d
    rw [m,positiveAt] at obs
    have yes : i ∈ fresh k x y a d.val := by simp [eq]
    have reach := next_iff.mpr (mem_union.mpr (.inr (mem_sdiff.mp yes).1) :
      i ∈ retained k x y a d.val ∪ restart k x y a d.val)
    have on : i ∈ retained k x y a (d.val+1) ↔ center = true ∧ hit = false := by
      rw [retained,mem_filter,and_iff_right (mem_univ _),and_iff_right reach]
      exact (direct_result j obs.1 center same).1
    ext l
    simp only [Action.newLanes,Action.joiners,mem_inter,mem_singleton]
    by_cases e : l = i
    · subst l
      rw [on]
      cases hit <;> cases center <;> simp
    · split <;> simp [e]

theorem takes_live (plan : admissibleStops k x y a r) (h : takes k x y a d act) :
    let V := retained k x y a (d.val+1)
    V = (retained k x y a d.val ∩ V) ∪ (pending a d.val ∩ V) ∪ act.joiners := by
  dsimp only
  rw [←takes_joiners plan h]
  ext i
  simp only [mem_inter,mem_union]
  have sub : i ∈ retained k x y a (d.val+1) →
      i ∈ retained k x y a d.val ∨ i ∈ act.newLanes ∨ i ∈ pending a d.val := by
    intro m
    have e := next_iff.mp (mem_filter.mp m).2.1
    rwa [takes_restart plan h,mem_union,mem_union] at e
  constructor
  · intro m
    rcases sub m with old|one|pair
    · exact .inl (.inl ⟨old,m⟩)
    · exact .inr ⟨one,m⟩
    · exact .inl (.inr ⟨pair,m⟩)
  · rintro ((h|h)|h) <;> exact h.2

#print axioms takes_live
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
