import HT3LaunchLazyLoop2752

/-! Recover all inputs of the lazy tip handler from its current list
length and the installed fields. This covers every nonce up to capacity. -/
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
  {j n : Nat} {c : Nat → Nat}

def cell (j n : Nat) := Frames.w (base j+32*n)

theorem cell_nat (hi : j < 824) (ok : n ≤ capacity j) :
    (cell j n).toNat = base j+32*n := by
  have endEq := (pool hi).2
  rw [cell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem cell_ok (hi : j < 824) (room : n < capacity j) : slotOK (cell j n) := by
  obtain ⟨lo,upper⟩ := pool hi
  have align := base_aligned j
  unfold slotOK
  rw [cell_nat hi room.le]
  exact ⟨by omega,by omega,by omega⟩

theorem tip_size (lo : 412 ≤ j) : capacity j = 5 := by
  simp [capacity,Uniform2752.Top.cap,show ¬ j < 2 by omega,show ¬ j < 412 by omega]

private theorem triples (lo : 412 ≤ j) (hi : j < 824) :
    ((buf j).truncate 32).zeroExtend 64 = buf j ∧ TopHash.Span (buf j) 72 := by
  have index : Frames.leafNo j < 412 := by
    unfold Frames.leafNo
    split <;> omega
  have addr : (buf j).toNat = 0x80000+72*Frames.leafNo j := by
    rw [buf,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  · constructor <;> (try unfold MEMORY_BYTES) <;> omega

theorem Inventory.tip_input (inv : Inventory s u c) (r : Loaded m h seed ra sp s)
    (pc : u.pc = seek m) (frame : u.getReg .x4 = addr j) (mode : u.getReg .x7 = 0)
    (lo : 412 ≤ j) (hi : j < 824) (room : c j < capacity j) :
    AppendTip m u j (Frames.w (base j)) (cell j (c j)) (c j) ∧
      TopHash.triple u = buf j ∧ TopHash.header u = Frames.header j (Frames.origin j) (Frames.level j) := by
  obtain ⟨ref,_,_,ports,x,y,heap,mem⟩ := inv.live.installed r saved_link
  have node := frame_bounds (j := j) (by omega) hi
  have up := frame_bounds (j := j/2) (by omega) (by omega)
  have fields := heap.readback j (by omega) hi
  have read (off : Nat) := live_word mem j off node.1.align
  obtain ⟨small,bufSpan⟩ := triples lo hi
  have triple : TopHash.triple u = buf j := by
    rw [TopHash.triple,frame]
    exact (read 40 (header_live (by omega) hi (.inr (.inr (.inr rfl))))).trans
      ((congrArg (BitVec.zeroExtend 64) (fields.triple lo)).trans small)
  have par : TopHash.parent u = addr (j/2) := inv.parent r frame (by omega) hi
  have head := inv.lists j (by omega) hi
  have dest : TopHash.slot u = cell j (c j) := by
    apply BitVec.eq_of_toNat_eq
    rw [cell_nat hi room.le,← head.finish,TopHash.slot,frame,word,
      show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]; rfl
  have low : slotOK (Frames.w (base j)) :=
    cell_ok hi (show 0 < capacity j by omega)
  have high := cell_ok hi room
  have span : TopHash.Span (u.getReg .x4) 64 := by rw [frame]; exact node.1
  refine ⟨⟨pc,frame,mode,?_,?_,?_,par,?_,?_,dest,?_,low,high,⟨by omega,hi⟩,
    ⟨ports,span,by rw [triple]; exact bufSpan⟩,⟨span,par.symm ▸ up.1,dest.symm ▸ slot_span high,
      by rw [frame,dest]; exact node.2.trans high.1,by rw [par,dest]; exact up.2.trans high.1⟩⟩,
    triple,?_⟩
  · rw [frame,ref]
    intro e
    have pos := Frames.addr_nat (j := j) (by omega)
    rw [e] at pos
    change 0x92040 = _ at pos
    omega
  · have left := fields.left
    rw [if_neg (by omega)] at left
    rw [field,frame]
    exact (read 16 (header_live (by omega) hi (.inr (.inl rfl)))).trans
      (congrArg (BitVec.zeroExtend 64) left)
  · have limit := (read 8 (header_live (by omega) hi (.inl rfl))).trans
      (congrArg (BitVec.zeroExtend 64) fields.limit)
    rw [field,field,frame,limit,BitVec.ult,decide_eq_true_eq,head.finish,list_limit hi]
    omega
  · have caller := heap.readback (j/2) (by omega) (by omega)
    have one : Frames.modulus (j/2) = 1 := by
      unfold Frames.modulus Uniform2752.Top.row
      split_ifs <;> first | rfl | omega
    rw [← one,TopHash.modulus,par]
    exact (live_word mem (j/2) 12 up.1.align (header_live (by omega) (by omega) (.inl rfl))).trans
      ((congrArg (BitVec.zeroExtend 64) caller.modulus).trans (node_modulus (by omega)).2)
  · rw [TopHash.start,frame]; exact (first_eq _ _).trans head.start
  · have bound := (pool hi).2
    rw [cell_nat hi room.le,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [TopHash.header,frame,mem _ (header_live (by omega) hi (.inr (.inr (.inl rfl))))]
    exact fields.header

#print axioms cell_nat
#print axioms cell_ok
#print axioms tip_size
#print axioms Inventory.tip_input
end Alias29.U2752.HT3.Launch.Group.Lazy
