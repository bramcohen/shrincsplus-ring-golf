import Uniform2754ChainLateProofPendingService
import Uniform2754ChainLateProofTraceSplit

/-! With no free service from the previous pair and no new lane,
a direct observation has to come from a retained lane. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}

def grant (k : Fin 3) (x : Ticket) (a : Schedule n j) (t : ℕ) :=
  ∃ d : Fin j, d.val+1 = t ∧ (∃ p, a d = .inr p) ∧
    (Event.path k x).dir d.val = (Event.path k x).dir t

theorem servedPending (plan : admissibleStops k x y a r) {d : Fin j} {i : Fin n} {u : Bool}
    (direct : a d = .inl (i,u)) (mem : i ∈ pending a d.val) : grant k x a d.val := by
  obtain ⟨v,hv,p,hp,b,rfl⟩ := pending_mem.mp mem
  refine ⟨v,hv,⟨p,hp⟩,?_⟩
  have prev := plan.1 v
  have now := plan.1 d
  rw [hp,positiveAt] at prev
  rw [direct,positiveAt,←hv] at now
  rw [←hv]
  by_contra ne
  exact pendingNoDirect (prev b).1 (prev b).2 (Ne.symm ne) u now.1

def needCenter (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (d : Fin j) :=
  ¬grant k x a d.val ∧ fresh k x y a d.val = ∅ ∧ (¬∃ p, a d = .inr p) ∧
    retained k x y a d.val ⊆ retained k x y a (d.val+1)

theorem centerPass (plan : admissibleStops k x y a r) (d : Fin j)
    (need : needCenter k x y a d) :
    ∃ i ∈ retained k x y a d.val, Event.digits x d.val ≤ Event.digits (y i) d.val := by
  obtain ⟨none,empty,single,stay⟩ := need
  cases e : a d with
  | inr p => exact (single ⟨p,e⟩).elim
  | inl q =>
    obtain ⟨i,u⟩ := q
    have hi : i ∈ retained k x y a d.val := by
      by_contra out
      have m : i ∈ fresh k x y a d.val := mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,.single d u e,out⟩,fun h => none (servedPending plan e h)⟩
      rw [empty] at m
      exact notMem_empty _ m
    have obs := plan.1 d
    rw [e,positiveAt] at obs
    have send : provides k x (y i) d.val := by
      cases u
      · exact .inr ⟨obs.1,obs.2 rfl⟩
      · exact .inl obs.1
    exact ⟨i,hi,((centerTest (mem_filter.mp hi).2.2).mp send).resolve_left
      (not_not.mpr (mem_filter.mp (stay hi)).2.2)⟩

#print axioms centerPass
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
