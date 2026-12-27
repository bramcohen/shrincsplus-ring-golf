import HT3LaunchLazyParentBound2752

/-! Apply the parent rule recursively over both subtrees, with the
bottom join as base. This includes the uneven levels around frame 51. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Frames (capacity)
variable {m : Mode} {h : Hash} {s u t z : MachineState} {seed : BitVec 128} {ra sp : Word}
  {a : Draw} {c d e : Nat → Nat} {i j k n b x y p q : Nat}

theorem Solver.tree {j : Nat} (lo : 2 ≤ j) (hi : j < 412) (r : Loaded m h seed ra sp s) :
    Solver m h s j := by
  by_cases bottom : 206 ≤ j
  · exact Solver.bottom bottom hi r
  apply Solver.parent lo (by omega) r
  exact ⟨Solver.tree (by omega) (by omega) r,Solver.tree (by omega) (by omega) r⟩
termination_by 412-j
decreasing_by all_goals omega

theorem Pending.finish (f : Pending m h s u t c d a n b k q)
    (hi : a.j < 206) (room : c a.j < capacity a.j) (r : Loaded m h seed ra sp s) :
    ∃ z e steps blocks p, Outcome m h s u z c e a.j steps blocks p q := by
  have lo := f.ready.lo
  rcases f.scan hi room r with ⟨z,x,hit⟩|⟨z,x,skip,next⟩
  · exact ⟨z,_,_,_,1,hit⟩
  have both : Both m h s a.j :=
    ⟨Solver.tree (by omega) (by omega) r,Solver.tree (by omega) (by omega) r⟩
  obtain ⟨v,e,y,k,p,tail⟩ := next.parentLoop hi (skip.root lo).inventory skip.children r both
  exact ⟨v,e,_,_,p,skip.continueWith tail⟩

theorem subtree_seek (lo : 2 ≤ j) (hi : j < 412) (r : Loaded m h seed ra sp s)
    (pc : AtSeek m u j) (inv : Inventory s u c) (rows : Forest u c j) :
    ∃ z d n b p, Outcome m h s u z c d j n b p 0 := Solver.tree lo hi r pc inv rows

#print axioms Solver.tree
#print axioms Pending.finish
#print axioms subtree_seek
end Alias29.U2752.HT3.Launch.Group.Lazy
