import HT3LaunchLazySubtree2752

/-! Read a suspended row at any PC and recover its seek entry when
execution returns. A disjoint subtree does not disturb this state. -/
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

structure AtSeek (m : Mode) (u : MachineState) (j : Nat) : Prop where
  pc : u.pc = seek m
  frame : u.getReg .x4 = addr j
  mode : u.getReg .x7 = 0

/-- A row's stored state between calls. When the row is full the
capacity check will bypass STEP and CUR. -/
def RowState (u : MachineState) (c : Nat → Nat) (j : Nat) : Prop :=
  c j < capacity j → ∃ a, a.j = j ∧
    a.drawn = cell a.child a.k ∧ a.base = Frames.w (base a.sibling) ∧
    word u (addr j) 24 = Frames.w a.step ∧
    ((a.seen = 0 ∧ word u (addr j) 28 = 0 ∧ c a.child = a.k ∧ c a.sibling = a.length) ∨
     (0 < a.seen ∧ a.seen ≤ a.length ∧ word u (addr j) 28 = a.cursor ∧ Balanced c a))

theorem RowState.empty (step : word u (addr j) 24 = 0) (cur : word u (addr j) 28 = 0)
    (left : c (2*j) = 0) (right : c (2*j+1) = 0) : RowState u c j :=
  fun _ => ⟨request j 0 false 0,rfl,rfl,rfl,step,.inl ⟨rfl,cur,left,right⟩⟩

theorem Asking.rest (p : Asking m u c a) : RowState u c a.j :=
  fun _ => ⟨a,rfl,p.atDraw,p.atStart,p.step,.inl ⟨p.fresh,p.cursor,p.child,p.sibling⟩⟩

theorem Parked.rest (p : Parked m s u c a) : RowState u c a.j :=
  fun _ => ⟨a,rfl,p.atDraw,p.atStart,p.step,.inr ⟨p.used,p.seen,p.cursor,p.toBalanced⟩⟩

theorem RowState.move (p : RowState u c j) (w : Aside m h s u z c d j n b) :
    RowState z d j := by
  intro room
  rw [w.length] at room
  obtain ⟨a,rfl,draw,start,step,kind⟩ := p room
  have same := w.keep _ (.inl rfl)
  have cur : word z (addr a.j) 28 = word u (addr a.j) 28 := by
    rw [word,show alignToDword 28#64 = 24 by rfl,same]; rfl
  have left : d a.child = c a.child := by
    rcases a.parts with ⟨l,_⟩|⟨r,_⟩
    · rw [l,w.left]
    rw [r,w.right]
  have right : d a.sibling = c a.sibling := by
    rcases a.parts with ⟨_,r⟩|⟨_,l⟩
    · rw [r,w.right]
    rw [l,w.left]
  refine ⟨a,rfl,draw,start,?_,?_⟩
  · rw [word,show alignToDword 24#64 = 24 by rfl,same]; exact step
  rw [cur,left,right]
  rcases kind with clear|⟨used,seen,cursor,counts⟩
  · exact .inl clear
  exact .inr ⟨used,seen,cursor,left.trans counts.child,right.trans counts.sibling⟩

theorem RowState.wake (p : RowState u c j) (lo : 2 ≤ j) (hi : j < 412)
    (atPC : AtSeek m u j) (room : c j < capacity j) :
    ∃ a, a.j = j ∧ (Asking m u c a ∨ (Arrival m u c a 25 ∧ Balanced c a ∧ 0 < a.seen)) := by
  obtain ⟨a,rfl,draw,start,step,kind⟩ := p room
  refine ⟨a,rfl,?_⟩
  rcases kind with ⟨fresh,cur,child,sib⟩|⟨used,seen,cursor,counts⟩
  · exact .inl ⟨lo,hi,atPC.pc,atPC.frame,atPC.mode,step,cur,room,fresh,child,sib,draw,start⟩
  exact .inr ⟨⟨⟨lo,hi,atPC.mode,step,seen,by rw [counts.child]; omega,
    counts.sibling.ge,draw,start⟩,.inr ⟨rfl,atPC.pc,atPC.frame,cursor⟩⟩,counts,used⟩

#print axioms RowState.empty
#print axioms Asking.rest
#print axioms Parked.rest
#print axioms RowState.move
#print axioms RowState.wake
end Alias29.U2752.HT3.Launch.Group.Lazy
