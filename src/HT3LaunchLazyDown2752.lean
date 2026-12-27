import HT3LaunchLazyTip2752

/-! A clear cursor descends on either STEP parity. The inventory and
pending draw survive the descent and disjoint work beneath the child. -/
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
variable {m : Mode} {h : Hash} {s u z : MachineState} {seed : BitVec 128} {ra sp : Word}
  {a : Draw} {c e : Nat → Nat} {steps blocks : Nat}

/-- At a clear cursor the next child supplies slot k. The sibling
already contains exactly the eligible partners. -/
structure Asking (m : Mode) (u : MachineState) (c : Nat → Nat) (a : Draw) : Prop where
  lo : 2 ≤ a.j
  hi : a.j < 412
  pc : u.pc = seek m
  frame : u.getReg .x4 = addr a.j
  mode : u.getReg .x7 = 0
  step : word u (addr a.j) 24 = Frames.w a.step
  cursor : word u (addr a.j) 28 = 0
  room : c a.j < capacity a.j
  fresh : a.seen = 0
  child : c a.child = a.k
  sibling : c a.sibling = a.length
  atDraw : a.drawn = cell a.child a.k
  atStart : a.base = Frames.w (base a.sibling)

theorem Asking.nodes (p : Asking m u c a) :
    a.j < a.child ∧ a.child < 824 ∧ a.j < a.sibling ∧ a.sibling < 824 ∧ a.child ≠ a.sibling := by
  have lo := p.lo
  have hi := p.hi
  unfold Draw.child Draw.sibling
  split <;> omega

private theorem offset_child (p : Asking m u c a) (inv : Inventory s u c) :
    addr (2*a.j) + offset (Frames.w a.step) = addr a.child := by
  have lo := p.lo
  have hi := p.hi
  obtain ⟨lt,top,_⟩ := p.nodes
  have count := (inv.lists a.child (by omega) top).bound
  rw [p.child] at count
  have lim := (pool top).2
  have small : a.step < 2^64 := by
    unfold Draw.step
    cases a.right <;> simp <;> omega
  have bit : side (Frames.w a.step) = a.bit := by
    apply BitVec.eq_of_toNat_eq
    rw [side,BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    change a.step &&& 1 = _
    rw [Nat.and_one_is_mod,Draw.step,Draw.bit]
    cases a.right <;> simp
  rw [offset,bit,Draw.bit,Draw.child]
  split
  · apply BitVec.eq_of_toNat_eq
    have pos := Frames.addr_nat (j := 2*a.j) (by omega)
    have next := Frames.addr_nat (j := 2*a.j+1) (by omega)
    have inc : ((1 : Word) <<< (6 : Nat)).toNat = 64 := rfl
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  · exact BitVec.add_zero _

theorem Asking.down (p : Asking m u c a) (inv : Inventory s u c)
    (loaded : Loaded m h seed ra sp s) :
    ∃ z, Steps m.image u 18 18 z ∧ Kept u z ∧ z.pc = seek m ∧
      z.getReg .x4 = addr a.child ∧ z.getReg .x7 = 0 ∧ Inventory s z c := by
  have row := inv.row loaded p.pc p.frame p.mode p.lo p.hi p.room
  have lo := p.lo
  have hi := p.hi
  have node := (frame_bounds (j := a.j) (by omega) (by omega)).1
  have inner : addr (2*a.j) ≠ 0 := by
    have pos := Frames.addr_nat (j := 2*a.j) (by omega)
    intro eq
    rw [eq] at pos
    change 0 = _ at pos
    omega
  obtain ⟨z,run,pc,frame,keep⟩ := descend_child (seek_code m) p.pc p.frame row.nonroot p.mode
    ⟨node.align,node.hi⟩ row.room row.left inner p.step p.cursor
  exact ⟨z,run,keep,pc,frame.trans (offset_child p inv),(keep.regs _ (by decide)).trans p.mode,
    (Work.ordinary (m := m) (h := h) (j := a.j) inv run keep).inventory⟩

/-- Arbitrary verified child work can return to this draw. The only
count that must increase is the one supplying the new slot. -/
theorem Asking.returned (p : Asking m u c a) (w : Work m h s u z c e a.j steps blocks)
    (pc : z.pc = loc (seek m) 18) (frame : z.getReg .x4 = addr a.child)
    (mode : z.getReg .x7 = 0) (more : c a.child < e a.child) :
    Arrival m z e a 16 := by
  have saved := w.keep _ (.inl rfl)
  refine ⟨⟨p.lo,p.hi,mode,?_,by rw [p.fresh]; exact Nat.zero_le _,
    by rw [← p.child]; exact more,by rw [← p.sibling]; exact w.grows _,p.atDraw,p.atStart⟩,
    .inl ⟨rfl,pc,frame,p.fresh,by rw [w.length]; exact p.room⟩⟩
  rw [word,show alignToDword 24#64 = 24 by rfl,saved]; exact p.step

#print axioms Asking.nodes
#print axioms Asking.down
#print axioms Asking.returned
end Alias29.U2752.HT3.Launch.Group.Lazy
