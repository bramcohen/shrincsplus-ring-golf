import Uniform2754IncompleteD1NextView

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j} {x : Ticket}
variable {y : Fin n → Ticket} {b : Trace n j} {μ : Fin n → ℕ} {p : ℚ}

theorem pairReady (legal : Legal k x y b)
    (fixed : ∀ i ∈ busy k x y b t, FixedAt k t (u.H i)) :
    readyPair k t u.H (active k x y b t) (waitingAt x b t) := by
  intro w eq
  have set : waiting b t = {w.inner,w.outer} := by rw [←waitingSet x,eq]; rfl
  have size := (mode_spec legal t).1
  rw [set,←queuedAt x,eq] at size
  have ne : w.inner ≠ w.outer := by
    intro same
    rw [same] at size
    simp at size
  have left : w.inner ∈ waiting b t := by simp [set]
  have right : w.outer ∈ waiting b t := by simp [set]
  refine ⟨ne,(fixed _ (mem_union.mpr (.inr left))).ready,
    (fixed _ (mem_union.mpr (.inr right))).ready,?_,?_⟩
  · exact fun h => disjoint_left.mp (busy_disjoint legal t) h left
  exact fun h => disjoint_left.mp (busy_disjoint legal t) h right

theorem makeView (legal : Legal k x y b) (core : Core k x y b t u.state μ p)
    (parent : Exposed k t u.P)
    (fixed : ∀ i ∈ busy k x y b t, FixedAt k t (u.H i)) :
    ∃ e : Frame.Exposure k t u, e.activeSet = active k x y b t ∧
      e.waiting = waitingAt x b t ∧ e.mask = μ ∧
      ∃ r, Tracks e.activeSet μ u.state.marks e.marked r := by
  obtain ⟨l,r,tr⟩ := core.rank.registered
  have pend : u.state.pending = queued b t := by
    have h := core.counts.busy
    rw [State.busy,core.center,busy_size legal] at h
    cases a : u.state.pending <;> cases d : queued b t <;>
      simp [a,d] at h ⊢
  refine ⟨⟨active k x y b t,waitingAt x b t,l,μ,
    fun i hi => (fixed i (mem_union.mpr (.inl hi))).ready,parent,pairReady legal fixed,?_,
    tr.distinct,fun i hi => tr.inside i (List.mem_toFinset.mp hi),?_,?_⟩,
    rfl,rfl,rfl,r,tr⟩
  · rw [queuedAt]
    unfold State.reset
    split <;> exact pend
  · unfold State.reset
    split <;> exact tr.left
  unfold State.reset
  split <;> exact core.center

#print axioms makeView
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
