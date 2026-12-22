import Uniform2754IncompleteD1TraceState
import Uniform2754IncompleteD1Carry
import Uniform2754IncompleteD1TurnList

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {x : Ticket} {y : Fin n → Ticket}
variable {tr : Trace n j} {s : State}

theorem matchingRebate (legal : Legal k x y tr) (seen : Recorded k x y tr t s) :
    let r := rowFor k n j
    rebate r t (s.reset r t) = rebate r t (pathState k x y tr t) := by
  intro r
  have a := Signals.reset seen
  have b := (pathFacts legal t).2.2
  have flags : (s.reset r t).flags = (pathState k x y tr t).flags := by
    apply Nat.eq_of_testBit_eq
    intro i
    exact Bool.eq_iff_iff.mpr ((a i).trans (b i).symm)
  unfold rebate
  rw [flags]

def writePick (old : ℕ → Option (Fin n)) (t : ℕ) (v : Option (Fin n)) :=
  fun u => if u = t then v else old u

theorem pickFacts {old : ℕ → Option (Fin n)} (clear : ∀ u ≥ t, old u = none)
    (v : Option (Fin n)) :
    writePick old t v t = v ∧
    (∀ u ≥ t+1, writePick old t v u = none) ∧
    (∀ u i, old u = some i → writePick old t v u = some i) := by
  refine ⟨if_pos rfl,?_,?_⟩
  · intro u hu
    rw [writePick,if_neg (by omega : u ≠ t)]
    exact clear u (by omega)
  intro u i hi
  have ne : u ≠ t := by
    rintro rfl
    rw [clear u le_rfl] at hi
    contradiction
  rw [writePick,if_neg ne,hi]

def receiver (p : Option (WaitingPair n)) (direct : Option (Fin n)) :=
  match p with
  | none => direct
  | some w => some w.outer

#print axioms matchingRebate
#print axioms pickFacts
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
