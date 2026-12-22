import Uniform2754LatePrefixTail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {q j : ℕ} {k : Fin 3} {x : Ticket} {y : Fin q → Ticket} {tr : Trace q j}

/-- Project a legal trace to the counts and flags. No rank masks are needed for this projection. -/
def pathState (k : Fin 3) (x : Ticket) (y : Fin q → Ticket) (tr : Trace q j) : ℕ → State
  | 0 => startState (active k x y tr 0).card
  | t+1 =>
    let r := rowFor k q j
    target r t ((pathState k x y tr t).reset r t) {} (physicalMove k x y tr t)

theorem pathFacts (legal : Legal k x y tr) (t : ℕ) :
    let s := pathState k x y tr t
    Entry (rowFor k q j) t s (busy k x y tr t) (observed k x y tr t) ∧
    s.center = (active k x y tr t).card ∧ Recorded k x y tr t s := by
  dsimp only
  induction t with
  | zero =>
    have z := core_start k x y tr
    rw [pathState]
    exact ⟨z.counts,z.center,signals_zero _ _ rfl _ _⟩
  | succ t ih =>
    obtain ⟨entry,center,flags⟩ := ih
    have step := accurate_move legal t
    rw [pathState]
    refine ⟨?_,step.center,flags.step legal center {}⟩
    rw [observed_next]
    exact entry.reset.advance entry.time _ _ (observation_cover _ _ _ _ _)
      step.busyCount step.added

#print axioms pathFacts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
