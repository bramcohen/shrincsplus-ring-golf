import HT3LaunchLazyResume2752

/-! Dispatch with the real capacity test at seek. Each execution either
stops without a HASH, or inserts one record and returns to the caller. -/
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
  {a : Draw} {c : Nat → Nat} {j k steps : Nat}

theorem Inventory.full (inv : Inventory s u c) (r : Loaded m h seed ra sp s)
    (pc : u.pc = seek m) (frame : u.getReg .x4 = addr j) (lo : 2 ≤ j) (hi : j < 824)
    (eq : c j = capacity j) :
    ∃ z, Steps m.image u 4 4 z ∧ z.pc = loc (seek m) 159 ∧ z.getReg .x4 = addr j ∧ Kept u z := by
  obtain ⟨ref,_,_,_,x,y,heap,mem⟩ := inv.live.installed r saved_link
  have node := (frame_bounds (j := j) (by omega) hi).1
  have limit := (live_word mem j 8 node.align (header_live (by omega) hi (.inl rfl))).trans
    (congrArg (BitVec.zeroExtend 64) (heap.readback j (by omega) hi).limit)
  have nr : root u = false := by
    rw [root,frame,ref]
    apply beq_eq_false_iff_ne.mpr
    intro e
    have pos := Frames.addr_nat (j := j) (by omega)
    rw [e] at pos
    change 0x92040 = _ at pos
    omega
  have full : TopSeek.full u = true := by
    rw [TopSeek.full,field,field,frame,limit,BitVec.ult,(inv.lists j lo hi).finish,
      eq,list_limit hi]
    simp
  obtain ⟨z,run,next,fr,keep⟩ := TopSeek.seek (seek_code m) pc
    (by rw [frame]; exact ⟨node.align,node.hi⟩)
  simp only [seekPC,seekCost,nr,full,Bool.false_eq_true,if_false,if_true] at run next
  exact ⟨z,run,next,fr.trans frame,keep⟩

/-- No query on either exit. A full frame takes the earlier branch
at seek. Exhaustion has actually compared the entire remaining suffix. -/
structure Stop (m : Mode) (h : Hash) (s u z : MachineState) (c : Nat → Nat) (a : Draw) (k steps : Nat) :
    Prop where
  run : Runs m h u z steps steps 0
  marks : ∀ q, Retained.Bank q → z.getMem q = u.getMem q
  inventory : Inventory s z c
  result :
    (c a.j = capacity a.j ∧ steps = 4 ∧ z.pc = loc (seek m) 159 ∧
      z.getReg .x4 = addr a.j ∧ Kept u z) ∨
    (c a.j < capacity a.j ∧ steps = k+(4*a.remaining+5) ∧ Exhausted m u z a)

theorem Arrival.dispatch (d : Arrival m u c a k) (inv : Inventory s u c)
    (r : Loaded m h seed ra sp s) :
    (∃ z steps, Stop m h s u z c a k steps) ∨
    (c a.j < capacity a.j ∧ ∃ z steps, Round m h s u z c a k steps 1) := by
  have hi := d.hi
  have small : a.j < 824 := by omega
  by_cases room : c a.j < capacity a.j
  · have entry := d.entry inv r room
    have l := d.layout inv
    obtain ⟨z,n,b,out⟩ := entry.run l r inv.live saved_link (inv.output d.lo d.hi room)
    by_cases one : b = 1
    · subst b
      exact .inr ⟨room,z,n,out⟩
    obtain ⟨rfl,price,miss,_⟩ := out.result.resolve_right (fun hit => one hit.1)
    have inv' := Round.inventory out d.toDemand inv room
    rw [bump.zero] at inv'
    exact .inl ⟨z,n,out.run,out.marks,inv',.inr ⟨room,price,miss⟩⟩
  have eq := le_antisymm (inv.lists a.j d.lo small).bound (Nat.le_of_not_lt room)
  obtain ⟨_,pc,frame,_⟩ := d.fromPC.resolve_left (fun child => room child.2.2.2.2)
  obtain ⟨z,run,next,fr,kept⟩ := inv.full r pc frame d.lo small eq
  have other := Work.ordinary (m := m) (h := h) (j := a.j) inv run kept
  exact .inl ⟨z,4,other.run,other.marks,other.inventory,.inl ⟨eq,rfl,next,fr,kept⟩⟩

#print axioms Inventory.full
#print axioms Arrival.dispatch
end Alias29.U2752.HT3.Launch.Group.Lazy
