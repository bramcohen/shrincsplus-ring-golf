import HT3LaunchLazyInventory2752

/-! Derive the draw and output layout from the live list lengths.
The addresses, modulus, alignment and end bounds use the installed geometry. -/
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
variable {m : Mode} {h : Hash} {s u : MachineState} {seed : BitVec 128} {ra sp : Word}
  {j : Nat} {a : Draw} {c : Nat → Nat}

/-- A canonical descriptor uses heap indices only. -/
def request (j k : Nat) (right : Bool) (seen : Nat) : Draw :=
  ⟨j,k,right,seen, Frames.w (base (if right then 2*j+1 else 2*j) + 32*k),
    Frames.w (base (if right then 2*j else 2*j+1))⟩

structure Demand (u : MachineState) (c : Nat → Nat) (a : Draw) : Prop where
  lo : 2 ≤ a.j
  hi : a.j < 412
  mode : u.getReg .x7 = 0
  step : word u (addr a.j) 24 = Frames.w a.step
  seen : a.seen ≤ a.length
  draw : a.k < c a.child
  partners : a.length ≤ c a.sibling
  atDraw : a.drawn = Frames.w (base a.child + 32*a.k)
  atStart : a.base = Frames.w (base a.sibling)

theorem Demand.children (d : Demand u c a) :
    2 ≤ a.child ∧ a.child < 824 ∧ 2 ≤ a.sibling ∧ a.sibling < 824 := by
  have lo := d.lo
  have hi := d.hi
  unfold Draw.child Draw.sibling
  split <;> omega

theorem Demand.layout (d : Demand u c a) (inv : Inventory s u c) : Layout u a := by
  obtain ⟨l1,h1,l2,h2⟩ := d.children
  have drawn := inv.lists a.child l1 h1
  have other := inv.lists a.sibling l2 h2
  have n := lt_of_lt_of_le d.draw drawn.bound
  have m := d.partners.trans other.bound
  obtain ⟨lo,hi⟩ := pool h1
  obtain ⟨lb,hb⟩ := pool h2
  have idx : a.drawn.toNat = base a.child + 32*a.k := by
    rw [d.atDraw,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have start : a.base.toNat = base a.sibling := by
    rw [d.atStart,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨d.lo,d.hi,d.mode,d.step,?_,other.start.trans d.atStart.symm,?_,
    by rw [start]; exact lb,by rw [start]; exact base_aligned _,by omega,d.seen⟩
  · simp only [drawn.start,d.atDraw,Frames.w,BitVec.ofNat_add]
  · have al := base_aligned a.child
    unfold slotOK
    rw [idx]
    exact ⟨by omega,by omega,by omega⟩

theorem Inventory.output (inv : Inventory s u c) (lo : 2 ≤ j) (hi : j < 412)
    (room : c j < capacity j) : Output u mutableWords j (c j) (Frames.modulus (j/2)) := by
  have small : j < 824 := by omega
  have head := inv.lists j lo small
  obtain ⟨lb,hb⟩ := pool small
  have start : (word u (addr j) 0).toNat = base j := by
    rw [head.start,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have last := head.finish
  obtain ⟨fit,modEq⟩ := node_modulus (j := j/2) (by omega)
  exact ⟨header_live (by omega) small (by simp),header_live (by omega) (by omega) (by simp),
    fit,modEq,by omega,by rw [start]; exact base_aligned _,by omega,by omega⟩

theorem Inventory.row (inv : Inventory s u c) (r : Loaded m h seed ra sp s)
    (pc : u.pc = seek m) (frame : u.getReg .x4 = addr j) (mode : u.getReg .x7 = 0)
    (lo : 2 ≤ j) (hi : j < 412) (room : c j < capacity j) : DrawRow u j := by
  have small : j < 824 := by omega
  apply draw_row ⟨pc,frame,mode,saved_link,inv.live⟩ r lo hi
    (header_live (by omega) small (by simp)) (header_live (by omega) small (by simp))
  rw [(inv.lists j lo small).finish,list_limit small]
  omega

theorem Inventory.parent (inv : Inventory s u c) (r : Loaded m h seed ra sp s)
    (frame : u.getReg .x4 = addr j) (lo : 2 ≤ j) (hi : j < 824) :
    field u 20 = addr (j/2) := by
  obtain ⟨_,_,_,_,x,y,heap,mem⟩ := inv.live.installed r saved_link
  have al := (frame_bounds (j := j) (by omega) hi).1.align
  have hdr := heap.readback j (by omega) hi
  rw [field,frame]
  refine (live_word mem j 20 al (header_live (by omega) hi (.inr (.inl rfl)))).trans
    ((congrArg (BitVec.zeroExtend 64) hdr.parent).trans ?_)
  apply BitVec.eq_of_toNat_eq
  have e := Frames.addr_nat (j := j/2) (by omega)
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]

/-- A child return can enter only with an output slot reserved.
A saved cursor re-enters at seek, which checks the capacity itself. -/
structure Arrival (m : Mode) (u : MachineState) (c : Nat → Nat) (a : Draw) (k : Nat) : Prop
    extends Demand u c a where
  fromPC :
    (k = 16 ∧ u.pc = loc (seek m) 18 ∧ u.getReg .x4 = addr a.child ∧ a.seen = 0 ∧
      c a.j < capacity a.j) ∨
    (k = 25 ∧ u.pc = seek m ∧ u.getReg .x4 = addr a.j ∧ word u (addr a.j) 28 = a.cursor)

theorem Arrival.entry {k : Nat} (d : Arrival m u c a k) (inv : Inventory s u c)
    (r : Loaded m h seed ra sp s) (room : c a.j < capacity a.j) : Entry m u a k := by
  rcases d.fromPC with ⟨cost,pc,frame,seen,_⟩ | ⟨cost,pc,frame,cur⟩
  · obtain ⟨lo,hi,_⟩ := d.children
    have parent := inv.parent r frame lo hi
    have eq : a.child/2 = a.j := by unfold Draw.child; split <;> omega
    rw [eq] at parent
    exact .inl ⟨cost,pc,frame,parent,seen⟩
  exact .inr ⟨cost,pc,frame,inv.row r pc frame d.mode d.lo d.hi room,cur⟩

#print axioms Arrival.entry
#print axioms Demand.children
#print axioms Demand.layout
#print axioms Inventory.output
#print axioms Inventory.row
#print axioms Inventory.parent
end Alias29.U2752.HT3.Launch.Group.Lazy
