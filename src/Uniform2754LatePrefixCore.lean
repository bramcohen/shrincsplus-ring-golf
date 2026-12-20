import Uniform2754LatePrefixDecision
import Uniform2754LatePrefixRankState
import Uniform2754LatePrefixOwner

/-! The count and rank part of the invariant, evaluated at any
positive completion of the current prefix. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ}

def rowFor (k : Fin 3) (n j : ℕ) : Row := ⟨Event.width k,n,j⟩

structure Core (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (s : State) (μ : Fin n → ℕ) (p : ℚ) : Prop where
  rank : Ranked k x y tr t s μ p
  counts : Entry (rowFor k n j) t s (busy k x y tr t) (observed k x y tr t)
  center : s.center = (active k x y tr t).card

theorem core_start (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) :
    Core k x y tr 0 (startState (active k x y tr 0).card) (fun _ => 0) 1 := by
  refine ⟨ranked_start _ _ _ _ _ rfl,⟨rfl,?_,?_,?_,?_⟩,rfl⟩
  · simp [State.busy,startState,busy,waiting_zero]
  · simp [startState,book,busy,waiting_zero,observed,lastObs_zero]
  · simp [staleSet,observed,lastObs_zero]
  · intro i
    exact le_rfl

def counted (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  book (phase (rowFor k n j) t) (busy k x y tr t) (observed k x y tr t)

structure Accurate (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j)
    (t : ℕ) (v : Move) : Prop where
  center : v.center = (active k x y tr (t+1)).card
  busyCount : v.center + 2*v.pending.toNat = (busy k x y tr (t+1)).card
  added : v.added = (newUses tr t \ counted k x y tr t).card
  check : v.check = decision k x y tr t

theorem Core.advance (z : Core k x y tr t s μ p) (h : Legal k x y tr)
    (hj : j < 44) (le : t ≤ j)
    (rest : ∀ i ∉ busy k x y tr t, ∃ H fee,
      Dormant k x j H (observed k x y tr t i) fee ∧ H (y i))
    {a d : List (Fin n)} (ids : Tracks (active k x y tr t) μ s.marks a d)
    (v : Move) (ok : Accurate k x y tr t v) :
    let r := rowFor k n j
    let m := splitAt μ (survivors k x y tr t) a s.marks
    let S := s.reset r t
    Core k x y tr (t+1) (target r t S m v)
      (advanceMask r t ((calendar k x y tr).helpers t) μ)
      (p * multiplier rankPrice r t S m v) := by
  have clear (i : Fin n) (use : i ∈ newUses tr t) : μ i = 0 := by
    obtain ⟨H,fee,old,hy⟩ := rest i (h.inactive use)
    exact h.clear z.rank.age use old hy
  have test : cohort k x y tr t μ v.check := by rw [ok.check]; exact h.decision le clear
  refine ⟨?_,?_,ok.center⟩
  · have marks : (s.reset (rowFor k n j) t).marks = s.marks := by
      unfold State.reset; split <;> rfl
    have center : (s.reset (rowFor k n j) t).center = (active k x y tr t).card := by
      unfold State.reset; split <;> exact z.center
    have rank : Ranked k x y tr t (s.reset (rowFor k n j) t) μ p :=
      ⟨by rw [marks]; exact z.rank.registered,z.rank.age,z.rank.waitingClear,
        z.rank.calendarEq,z.rank.cost⟩
    have ids' : Tracks (active k x y tr t) μ (s.reset (rowFor k n j) t).marks a d := by
      rw [marks]; exact ids
    have step := rank.advance h hj le center clear ids' v test
    dsimp only at step
    rw [marks] at step
    exact step
  · rw [observed_next]
    exact z.counts.reset.advance z.counts.time _ v (observation_cover _ _ _ _ _)
      ok.busyCount ok.added

#print axioms Core.advance
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
