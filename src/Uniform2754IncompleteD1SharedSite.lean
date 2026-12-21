import Uniform2754IncompleteD1LiveFrame
import Uniform2754IncompleteD1PinWeight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
variable {q t : ℕ} {j : Fin 44} {k : Fin 3} {z : ℕ × ℕ}
variable {u : LateCount.Full.Alive.Prefix.Frame q j.val} {x y : Ticket}

theorem LiveFrame.site (v : LiveFrame k j z t u) (hx : u.P x) (hy : u.P y)
    (d : ℕ) (hd : d ≤ t) : (Event.path k x).site d = (Event.path k y).site d := by
  induction d with
  | zero =>
    apply Fin.ext
    have eq := congrArg Fin.val (v.owner x y hx hy)
    exact eq
  | succ d ih =>
    rw [Path.follows,Path.follows,ih (by omega),
      show (Event.path k x).dir d = (Event.path k y).dir d from v.turns x y hx hy d hd]

theorem LiveFrame.targets (v : LiveFrame k j z t u) {c : Bool}
    (hx : parentTurn u.P t c x) (hy : parentTurn u.P t c y) (b : Bool) :
    directSite (Event.path k x) t b = directSite (Event.path k y) t b ∧
    LateCount.Full.Alive.Prefix.pairSite (Event.path k x) t b = LateCount.Full.Alive.Prefix.pairSite (Event.path k y) t b := by
  have dir : (Event.path k x).dir t = (Event.path k y).dir t := hx.2.trans hy.2.symm
  simp only [directSite,LateCount.Full.Alive.Prefix.pairSite,Sibling,dir,v.site hx.1 hy.1 t le_rfl,and_self]

#print axioms LiveFrame.targets
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
