import Uniform2754IncompleteD1SingleChild
import Uniform2754IncompleteD1LeafCases

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j}
variable (e : Frame.Exposure k t u) (z : TurnCase n) (d : Fin n → ℕ)

def laneFlag (i : Fin n) :=
  decide (i ∉ book (phase (rowFor k n j) t) (busySet e) d)

def moveFor (c : Choice n) :=
  let r := rowFor k n j
  let s := u.state.reset r t
  let mode := z.mode e.waiting
  let i := z.kept.card
  let next := i+(mode == 2).toNat
  match c with
  | .idle => {idleAction r t s i mode with weight := 1, shift := 0}
  | .single l visit far => directMove s next (laneFlag e d l) (directTest visit far)
  | .pair l o => doubleMove s next (laneFlag e d l) (laneFlag e d o)

theorem moveFor_eq {x : Ticket} {y : Fin n → Ticket} {b : Trace n j} {c : Choice n}
    (legal : Legal k x y b) (le : t ≤ j)
    (act : e.activeSet = active k x y b t) (wait : e.waiting = waitingAt x b t)
    (dates : d = observed k x y b t) (eq : realized e.activeSet e.waiting x y t = z)
    (m : matchesChoice k t x y b c) :
    physicalMove k x y b t = moveFor e z d c := by
  obtain ⟨pend,kept,mode,busyEq,_⟩ := turnFacts e act wait eq
  have flag (l : Fin n) : freshAt k x y b t l = laneFlag e d l := by
    rw [laneFlag,busySet,busyEq,dates]
    rfl
  cases c with
  | idle =>
    exact idlePhysical legal le m pend (e.size.trans (congrArg Finset.card act))
      (congrArg Finset.card kept) mode
  | single l visit far =>
    rw [directPhysical m.1 m.2.2.2 pend,←kept,←mode,flag]
    rfl
  | pair i o =>
    obtain ⟨p,h,rfl,rfl⟩ := m
    rw [doublePhysical h pend]
    simp only [moveFor,kept,mode,flag]

#print axioms moveFor_eq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
