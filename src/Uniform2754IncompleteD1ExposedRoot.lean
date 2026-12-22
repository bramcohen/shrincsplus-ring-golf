import Uniform2754IncompleteD1TurnCover
import Uniform2754IncompleteD1StepFactors

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Frame
variable {n j : ℕ}

theorem ownerReady (k : Fin 3) (o : Fin (Event.width k)) :
    Exposed k 0 (parentEvent k o) := by
  intro a _ m x b h
  simp only [parentEvent,Event.owner,Wide.owner]
  exact h

def exposureRoot (k : Fin 3) (o : Fin (Event.width k)) (S : Finset (Fin n)) :
    Exposure k 0 (Frame.first (j:=j) k o S) := by
  refine ⟨S,none,[],fun _ => 0,?_,ownerReady k o,?_,?_,.nil,?_,?_,?_⟩
  · intro i hi
    change Exposed k 0 (ownerLane k (fixedOwner k o) S i)
    have eq : ownerLane k (fixedOwner k o) S i = parentEvent k o := by
      funext y
      rw [ownerLane,if_pos hi,fixed_eq]
      rfl
    rw [eq]
    exact ownerReady k o
  · intro w eq
    contradiction
  · simp only [Frame.first,State.reset]; split <;> rfl
  · simp
  · simp only [Frame.first,State.reset]; split <;> rfl
  · simp only [Frame.first,State.reset]; split <;> rfl

def waitingAt (x : Ticket) (tr : Trace n j) : ℕ → Option (WaitingPair n)
  | 0 => none
  | t+1 =>
    let b := Event.turn x t
    match atTime tr t with
    | some (.inr l) => some ⟨l b,l (!b),b⟩
    | _ => none

theorem waitingMode (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ)
    (K : Finset (Fin n)) :
    let p := waitingAt x tr t
    (realized K p x y t).mode p = modeOf x y tr t := by
  cases t with
  | zero => rfl
  | succ t =>
    cases h : atTime tr t with
    | none => simp only [waitingAt,modeOf,h]; rfl
    | some a =>
      cases a with
      | inl a => simp only [waitingAt,modeOf,h]; rfl
      | inr l =>
        simp only [waitingAt,h]
        exact realized_mode l h

#print axioms waitingMode
#print axioms exposureRoot
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
