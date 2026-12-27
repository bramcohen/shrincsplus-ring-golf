import HT3LaunchLazyParentScan2752

/-! At each missed draw the two children together have one fewer
free slot. The same pair of child proofs works on every turn. -/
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

def Both (m : Mode) (h : Hash) (s : MachineState) (j : Nat) :=
  Solver m h s (2*j) ∧ Solver m h s (2*j+1)

theorem Both.pick (f : Both m h s a.j) : Solver m h s a.child := by
  rcases a.parts with ⟨l,_⟩|⟨r,_⟩
  · rw [l]; exact f.1
  rw [r]; exact f.2

theorem Asking.parentLoop {u : MachineState} {c : Nat → Nat} {a : Draw}
    (ask : Asking m u c a) (hi : a.j < 206) (inv : Inventory s u c)
    (sides : Children u c a.j) (r : Loaded m h seed ra sp s) (solvers : Both m h s a.j) :
    ∃ z d n b p, Outcome m h s u z c d a.j n b p (resumeCost a.j) := by
  rcases ask.childRun hi inv sides r solvers.pick with ⟨z,d,n,b,stop⟩|⟨t,d,n,b,entry,less⟩
  · exact ⟨z,d,n,b,0,stop⟩
  rcases entry.scan hi ask.room r with ⟨z,x,hit⟩|⟨z,x,skip,next⟩
  · exact ⟨z,_,_,_,1,hit⟩
  obtain ⟨v,e,y,k,p,tail⟩ := next.parentLoop hi (skip.root ask.lo).inventory skip.children r solvers
  exact ⟨v,e,_,_,p,skip.continueWith tail⟩
termination_by openChildren c a.j
decreasing_by exact less

theorem Outcome.release (f : Outcome m h s u z c d j n b p q) :
    Outcome m h s u z c d j n b p 0 :=
  ⟨f.toPath,f.length,by have := f.cost; omega,f.result⟩

theorem Arrival.parent (f : Arrival m u c a 25) (hi : a.j < 206)
    (room : c a.j < capacity a.j) (balanced : Balanced c a)
    (inv : Inventory s u c) (sides : Children u c a.j) (r : Loaded m h seed ra sp s)
    (solvers : Both m h s a.j) :
    ∃ z d n b p, Outcome m h s u z c d a.j n b p 0 := by
  have entry := f.pending balanced sides inv h
  rcases entry.scan hi room r with ⟨z,x,hit⟩|⟨z,x,skip,next⟩
  · exact ⟨z,_,_,_,1,hit⟩
  obtain ⟨v,e,y,k,p,tail⟩ := next.parentLoop hi (skip.root f.lo).inventory skip.children r solvers
  exact ⟨v,e,_,_,p,skip.continueWith tail⟩

#print axioms Both.pick
#print axioms Asking.parentLoop
#print axioms Outcome.release
#print axioms Arrival.parent
end Alias29.U2752.HT3.Launch.Group.Lazy
