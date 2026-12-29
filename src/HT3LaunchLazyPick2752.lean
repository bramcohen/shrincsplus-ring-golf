import HT3LaunchLazyDown2752

/-! Descend and draw at a bottom join, or take the full-child
branch. Exhaustion of this partner range requests the opposite tip. -/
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
  {a : Draw} {c : Nat → Nat} {steps : Nat}

def Draw.otherSide (a : Draw) := request a.j a.length (!a.right) 0

theorem Draw.turn (a : Draw) : a.otherSide.child = a.sibling ∧
    a.otherSide.sibling = a.child ∧ a.otherSide.step = a.step+1 ∧ a.otherSide.length = a.k+1 := by
  cases side : a.right <;>
    simp [Draw.otherSide,request,Draw.child,Draw.sibling,Draw.step,Draw.length,side]
  omega

/-- A bottom join has two tips of five slots each. -/
def free (c : Nat → Nat) (a : Draw) := 10 - (c a.child + c a.sibling)

theorem Asking.tips (p : Asking m u c a) (bottom : 206 ≤ a.j) (inv : Inventory s u c) :
    412 ≤ a.child ∧ 412 ≤ a.sibling ∧ c a.child ≤ 5 ∧ c a.sibling ≤ 5 ∧
      a.remaining ≤ 5 ∧ capacity a.j ≤ 14 := by
  obtain ⟨_,top,_,high,_⟩ := p.nodes
  have left : 412 ≤ a.child := by unfold Draw.child; split <;> omega
  have right : 412 ≤ a.sibling := by unfold Draw.sibling; split <;> omega
  have l := (inv.lists a.child (by omega) top).bound
  have r := (inv.lists a.sibling (by omega) high).bound
  rw [tip_size left] at l
  rw [tip_size right] at r
  refine ⟨left,right,l,r,?_,?_⟩
  · rw [Draw.remaining,p.fresh,Nat.sub_zero,← p.sibling]; exact r
  · have hi := p.hi
    unfold capacity Uniform2752.Top.cap Uniform2752.Top.row
    split_ifs <;> first | decide | omega

theorem Asking.advance (p : Asking m u c a)
    (miss : Exhausted m t z a) : Asking m z (bump c a.child 1) a.otherSide := by
  obtain ⟨lt,_,_,_,ne⟩ := p.nodes
  obtain ⟨child,sib,step,len⟩ := a.turn
  refine ⟨p.lo,p.hi,miss.pc,miss.frame,miss.mode,?_,miss.cur,?_,rfl,?_,?_,rfl,rfl⟩
  · rw [step]; exact miss.step
  · change bump c a.child 1 a.j < capacity a.j
    rw [bump,if_neg (ne_of_lt lt),Nat.add_zero]; exact p.room
  · rw [child,bump,if_neg ne.symm,Nat.add_zero,p.sibling]; rfl
  · rw [sib,len,bump,if_pos rfl,p.child]

structure Picked (m : Mode) (h : Hash) (s u t : MachineState) (c : Nat → Nat) (a : Draw)
    (steps : Nat) : Prop where
  arrival : Arrival m t (bump c a.child 1) a 16
  work : ∀ j, j < 824 → j ≠ a.child → Work m h s u t c (bump c a.child 1) j steps 1
  price : steps ≤ 119
  room : c a.child < 5
  trace : ∃ x v, Steps m.image u 18 18 x ∧ Kept u x ∧
    Filled m h s x v t c a.child ∧ steps = 18+tipSteps v (c a.child)

/-- A full child branches out of seek before reading the triple.
Otherwise its new slot is ready for the parent's partner search. -/
theorem Asking.pick (p : Asking m u c a) (bottom : 206 ≤ a.j) (inv : Inventory s u c)
    (r : Loaded m h seed ra sp s) :
    (c a.child = 5 ∧ ∃ z, Steps m.image u 22 22 z ∧ Kept u z ∧
      z.pc = loc (seek m) 159 ∧ z.getReg .x4 = addr a.child) ∨
    ∃ t steps, Picked m h s u t c a steps := by
  obtain ⟨lt,hi,_⟩ := p.nodes
  obtain ⟨tip,_,bound,_⟩ := p.tips bottom inv
  obtain ⟨x,down,kept,pc,frame,mode,next⟩ := p.down inv r
  by_cases full : c a.child = 5
  · obtain ⟨z,run,here,pos,other⟩ := next.full r pc frame (by omega) hi
      (full.trans (tip_size tip).symm)
    exact .inl ⟨full,z,down.trans run,kept.trans other,here,pos⟩
  have room : c a.child < 5 := by omega
  obtain ⟨v,t,b⟩ := next.fill r pc frame mode tip hi (by rw [tip_size tip]; exact room)
  have work (j : Nat) (high : j < 824) (ne : j ≠ a.child) :
      Work m h s u t c (bump c a.child 1) j (18+tipSteps v (c a.child)) 1 :=
    (Work.ordinary inv down kept).trans (b.work j high ne)
  have back := work a.j (by omega) (ne_of_lt lt)
  have a' := p.returned back b.append.pc b.append.frame b.append.mode
    (by rw [bump,if_pos rfl]; omega)
  exact .inr ⟨t,_,a',work,by have := b.cost; omega,room,x,v,down,kept,b,rfl⟩

#print axioms Draw.turn
#print axioms Asking.tips
#print axioms Asking.advance
#print axioms Asking.pick
end Alias29.U2752.HT3.Launch.Group.Lazy
