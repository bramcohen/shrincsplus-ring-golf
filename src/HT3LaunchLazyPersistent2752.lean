import HT3LaunchLazyBalance2752

/-! Keep the final draw and its two exact counts through an
arbitrary number of failed turns at the bottom of the heap. -/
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
  {a : Draw} {c d e : Nat → Nat} {i j k x y n draws pairs : Nat}

/-- At a bottom join a full tip is necessarily the left one.
At that point both tips have run out of slots. -/
def Blocked (m : Mode) (z : MachineState) (d : Nat → Nat) (j : Nat) :=
  z.pc = loc (seek m) 159 ∧
    ((z.getReg .x4 = addr j ∧ d j = capacity j) ∨
     (z.getReg .x4 = addr (2*j) ∧ d (2*j) = 5 ∧ d (2*j+1) = 5))

def BottomExit (m : Mode) (s z : MachineState) (d : Nat → Nat) (j pairs : Nat) :=
  (pairs = 0 ∧ Blocked m z d j) ∨
  (pairs = 1 ∧ ∃ row, row.j = j ∧ Parked m s z d row)

theorem Asking.blocked (p : Asking m u c a) (bottom : 206 ≤ a.j)
    (inv : Inventory s u c) (full : c a.child = 5)
    (pc : z.pc = loc (seek m) 159) (frame : z.getReg .x4 = addr a.child) :
    Blocked m z c a.j := by
  obtain ⟨_,_,_,bound,_⟩ := p.tips bottom inv
  have slot := p.child
  have partner := p.sibling
  have side : a.right = false := by
    cases h : a.right
    · rfl
    simp [Draw.length,h] at partner
    omega
  simp [Draw.length,Draw.child,Draw.sibling,side] at partner frame full slot
  exact ⟨pc,.inr ⟨frame,full,by omega⟩⟩

theorem Visit.exit (v : Visit m h s u t z c a x y 1) (ask : Asking m u c a) :
    BottomExit m s z (post c a 1) a.j 1 := by
  obtain ⟨i,_,park⟩ := v.park ask
  exact .inr ⟨rfl,a.next i,rfl,park⟩

/-- Strengthen the clear-CUR execution by keeping the terminal
counts. The earlier Finished proof still supplies the trace and price. -/
theorem Asking.persistent {u : MachineState} {c : Nat → Nat} {a : Draw}
    (ask : Asking m u c a) (lo : 206 ≤ a.j) (inv : Inventory s u c)
    (r : Loaded m h seed ra sp s) :
    ∃ z d n draws pairs, Finished m h s u z c d a n draws pairs ∧ BottomExit m s z d a.j pairs := by
  rcases ask.pick lo inv r with ⟨full,z,run,keep,here,frame⟩ | ⟨t,x,p⟩
  · exact ⟨z,c,22,0,0,⟨fun _ _ => Work.ordinary inv run keep,rfl,rfl,by decide,
      .inl ⟨rfl,a.child,.inl rfl,full,here,frame⟩⟩,
      .inl ⟨rfl,ask.blocked lo inv full here frame⟩⟩
  obtain ⟨z,y,b,v⟩ := p.visit ask lo inv r
  rcases v.result with ⟨rfl,_,next⟩ | ⟨rfl,_⟩
  · have advance := v.work 1 ask.root
    rw [post,bump.zero] at advance
    have fuel := v.fuel
    obtain ⟨f,d,n,draws,pairs,out,last⟩ := next.persistent lo advance.inventory r
    exact ⟨f,d,_,_,pairs,v.prepend ask out,last⟩
  exact ⟨z,_,_,1,1,v.finish ask,v.exit ask⟩
termination_by free c a
decreasing_by omega

#print axioms Asking.blocked
#print axioms Visit.exit
#print axioms Asking.persistent
end Alias29.U2752.HT3.Launch.Group.Lazy
