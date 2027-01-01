import HT3LaunchLazyParentLoop2752

/-! Compose the two child proofs at a nonroot parent. Instantiate
immediately at frames 103 through 205 over their disjoint bottom joins. -/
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

/-- The parent's execution is derived from the two child rules.
Each rule applies at the current, possibly nonempty, child lists. -/
theorem Solver.parent (lo : 2 ≤ j) (hi : j < 206)
    (r : Loaded m h seed ra sp s) (children : Both m h s j) : Solver m h s j := by
  intro u c pc inv forest
  have top : j < 412 := by omega
  by_cases room : c j < capacity j
  · have sides := forest.children (by omega)
    obtain ⟨a,rfl,entry⟩ := (forest.atRoot top).wake lo top pc room
    rcases entry with ask | ⟨resume,balanced,_⟩
    · obtain ⟨z,d,n,b,p,out⟩ := ask.parentLoop hi inv sides r children
      exact ⟨z,d,n,b,p,out.release⟩
    exact resume.parent hi room balanced inv sides r children
  have full := le_antisymm (inv.lists j lo (by omega)).bound (Nat.le_of_not_lt room)
  obtain ⟨z,run,atFull,frame,keep⟩ := inv.full r pc.pc pc.frame lo (by omega) full
  have cost := stop_min lo hi
  exact ⟨z,c,4,0,0,Path.ordinary inv run keep,rfl,by simp; omega,
    .inl ⟨rfl,j,.here,by omega,full,atFull,frame⟩⟩

theorem Solver.parents (lo : 103 ≤ j) (hi : j < 206) (r : Loaded m h seed ra sp s) :
    Solver m h s j :=
  Solver.parent (by omega) hi r ⟨Solver.bottom (by omega) (by omega) r,
    Solver.bottom (by omega) (by omega) r⟩

/-- The two bottom children need not share the same history. -/
theorem parent_seek (lo : 103 ≤ j) (hi : j < 206) (r : Loaded m h seed ra sp s)
    (pc : AtSeek m u j) (inv : Inventory s u c) (rows : Forest u c j) :
    ∃ z d n b p, Outcome m h s u z c d j n b p 0 := Solver.parents lo hi r pc inv rows

#print axioms Solver.parent
#print axioms Solver.parents
#print axioms parent_seek
end Alias29.U2752.HT3.Launch.Group.Lazy
