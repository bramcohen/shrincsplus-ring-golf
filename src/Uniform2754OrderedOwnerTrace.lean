import Uniform2754OrderedStopInput
import Uniform2754OrderedSurvivorForced
import Uniform2754OrderedSurvivorBranch
import Uniform2754OrderedSurvivorCarry
import Uniform2754OrderedContinuingPacket
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace Survival
variable {p : Fin 44} {d g l : ℕ}

variable {H : Ticket → Prop} {i : ℕ}



theorem traceThrough (p : Fin 44) (k : Fin 3) (x y : Ticket)
    (h : pattern p.val d (len g d) x) :
    (∀ n ≤ d, n ≤ g → (carry k x p g y).site (p.val+1+n) = (Event.path k x).site (p.val+1+n)) ∧
    (∀ n < len g d, (Reentry.slot (carry k x p g y) (Event.path k x) (p.val+1) n).live = true ↔ n < d) := by
  have bit (n : ℕ) (hn : n < g) : (carry k x p g y).dir (p.val+1+n) = !(Event.turn x p.val) := by
    have e : (carry k x p g y).dir (p.val+1+n) = (firstFrame k x p.val).turnBit false := by
      simp [carry,walk,travel,show ¬p.val+1+n<p.val by omega,show p.val+1+n≠p.val by omega,
        show p.val+1+n<p.val+1+g by omega]
    rw [e]
    change (if !(Event.turn x p.val) then !false else false) = _
    cases Event.turn x p.val <;> decide
  have site (n : ℕ) (hn : n ≤ d) (ng : n ≤ g) :
      (carry k x p g y).site (p.val+1+n) = (Event.path k x).site (p.val+1+n) := by
    induction n with
    | zero => exact carryStarts p g k x y
    | succ n ih =>
      rw [←Nat.add_assoc,Path.follows,Path.follows,ih (by omega) (by omega),bit n (by omega)]
      have e : Event.turn x (p.val+1+n) ≠ Event.turn x p.val :=
        fun eq => (show n≠d by omega) ((h n (by unfold len;omega)).mp eq)
      have eq : (!(Event.turn x p.val)) = Event.turn x (p.val+1+n) := by
        cases a : Event.turn x p.val <;> cases b : Event.turn x (p.val+1+n) <;> simp [a,b] at e ⊢
      rw [eq]
      rfl


  refine ⟨site,?_⟩
  intro n hn
  have e := h n hn
  unfold len at hn
  have nd : n ≤ d := by omega
  unfold Reentry.slot Reentry.event
  simp only [emit,site n nd (by omega),if_true,bit n (by omega)]
  change (if (!(Event.turn x p.val)) = Event.turn x (p.val+1+n) then
    Reentry.Event.follow else Reentry.Event.depart).live = true ↔ n < d
  change Event.turn x (p.val+1+n) = Event.turn x p.val ↔ n=d at e
  cases a : Event.turn x p.val <;> cases b : Event.turn x (p.val+1+n) <;>
    simp [a,b,Reentry.Event.live] at e ⊢ <;> omega


theorem terminalTrace (p : Fin 44) (k : Fin 3) (x y : Ticket)
    (h : pattern p.val d (len g d) x) (le : d ≤ g)
    (lo : p.val+1 ≤ 36) (cross : 36 ≤ p.val+1+d) :
    (carry k x p g y).site 36 = (Event.path k x).site 36 ∧
      Stopping.trace (p.val+1+g-36) (p.val+1+d-36) (carry k x p g y) (Event.path k x) := by
  obtain ⟨site,run⟩ := traceThrough p k x y h
  constructor
  · have e := site (36-(p.val+1)) (by omega) (by omega)
    rwa [Nat.add_sub_of_le lo] at e
  intro n hn
  have b := run (36-(p.val+1)+n) (by unfold len at *;omega)
  unfold Reentry.slot at b ⊢
  rw [←Nat.add_assoc,Nat.add_sub_of_le lo] at b
  rw [b]
  omega
#print axioms terminalTrace
end Survival
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
