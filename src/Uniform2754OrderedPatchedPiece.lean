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


theorem prescribed (p : Fin 44) (k : Fin 3) (x y : Ticket)
    (h : pattern p.val d (len g d) x) (le : d ≤ g) :
    piece (carry k x p g y) (Event.path k x) (p.val+1) g d := by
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

  rcases le.eq_or_lt with eq|lt
  · subst d
    simpa [piece,depth,target] using site g le_rfl le_rfl
  simp only [piece,depth,target,if_pos lt,min_eq_right (show d+1 ≤ g by omega)]
  rw [←Nat.add_assoc,Path.follows,site d le_rfl lt.le,bit d lt]
  have eq : Event.turn x (p.val+1+d) = Event.turn x p.val :=
    (h d (by unfold len;omega)).mpr rfl
  change move _ (!(Event.turn x p.val)) = move _ (!(Event.turn x (p.val+1+d)))
  rw [eq]

#print axioms prescribed
end Survival
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
