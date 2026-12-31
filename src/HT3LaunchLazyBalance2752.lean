import HT3LaunchLazyFirst2752

/-! Capture both child lengths at a saved cursor. The next empty
suffix can then turn into a real request on the opposite side. -/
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

/-- After the draw, the drawing child has just supplied slot k. -/
structure Balanced (c : Nat → Nat) (a : Draw) : Prop where
  child : c a.child = a.k + 1
  sibling : c a.sibling = a.length

theorem Asking.balanced (p : Asking m u c a) : Balanced (bump c a.child 1) a := by
  have ne := p.nodes.2.2.2.2
  exact ⟨by rw [bump,if_pos rfl,p.child],
    by rw [bump,if_neg ne.symm,Nat.add_zero,p.sibling]⟩

theorem Balanced.next (b : Balanced c a) (lo : 2 ≤ a.j) (i : Nat) :
    Balanced (bump c a.j 1) (a.next i) := by
  have left : a.child ≠ a.j := by unfold Draw.child; split <;> omega
  have right : a.sibling ≠ a.j := by unfold Draw.sibling; split <;> omega
  constructor
  · change bump c a.j 1 a.child = a.k + 1
    rw [bump,if_neg left,Nat.add_zero,b.child]
  · change bump c a.j 1 a.sibling = a.length
    rw [bump,if_neg right,Nat.add_zero,b.sibling]

theorem Balanced.turn (b : Balanced c a) (p : Demand u c a)
    (room : c a.j < capacity a.j) (miss : Exhausted m u z a) :
    Asking m z c a.otherSide := by
  obtain ⟨child,sib,step,len⟩ := a.turn
  exact ⟨p.lo,p.hi,miss.pc,miss.frame,miss.mode,by rw [step]; exact miss.step,miss.cur,
    room,rfl,by rw [child,b.sibling]; rfl,by rw [sib,len,b.child],rfl,rfl⟩

structure Parked (m : Mode) (s z : MachineState) (c : Nat → Nat) (a : Draw) : Prop
    extends Suspended m s z c a, Balanced c a where
  used : 0 < a.seen

theorem Visit.park (v : Visit m h s u t z c a x y 1) (ask : Asking m u c a) :
    ∃ i, i < a.remaining ∧ Parked m s z (post c a 1) (a.next i) := by
  obtain ⟨_,i,lt,_,_,saved⟩ := v.result.resolve_left (fun h => by have := h.1; omega)
  exact ⟨i,lt,saved,ask.balanced.next ask.lo i,Nat.zero_lt_succ _⟩

/-- A caller can run any code preserving the parent and the lengths
of its two children. Their records are read afresh on reentry. -/
structure Aside (m : Mode) (h : Hash) (s u z : MachineState) (c d : Nat → Nat)
    (j x y : Nat) : Prop extends Work m h s u z c d j x y where
  left : d (2*j) = c (2*j)
  right : d (2*j+1) = c (2*j+1)

theorem Aside.trans (b : Aside m h s u t c d j x y) (f : Aside m h s t z d e j i k) :
    Aside m h s u z c e j (x+i) (y+k) :=
  ⟨b.toWork.trans f.toWork,f.left.trans b.left,f.right.trans b.right⟩

theorem Parked.resume (p : Parked m s u c a) (b : Aside m h s u z c d a.j x y)
    (pc : z.pc = seek m) (frame : z.getReg .x4 = addr a.j) (mode : z.getReg .x7 = 0) :
    Arrival m z d a 25 ∧ Balanced d a ∧ 0 < a.seen := by
  refine ⟨p.reenter b.toWork pc frame mode,⟨?_,?_⟩,p.used⟩
  · rw [← p.child,Draw.child]
    split
    · exact b.right
    exact b.left
  · rw [← p.sibling,Draw.sibling]
    split
    · exact b.left
    exact b.right

#print axioms Asking.balanced
#print axioms Balanced.next
#print axioms Balanced.turn
#print axioms Visit.park
#print axioms Aside.trans
#print axioms Parked.resume
end Alias29.U2752.HT3.Launch.Group.Lazy
