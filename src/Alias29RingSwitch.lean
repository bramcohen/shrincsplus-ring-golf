import Alias29RingEnter
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

def pos (j : Nat) := 8224+32*j
def firstBuf : Nat := 0xa8000
def altBuf : Nat := 0xb8020
theorem slotOk {j : Nat} (h : j < 46) : Slot (pos j) := by unfold Slot pos;omega
theorem initial {s : MachineState} (hp : s.pc = pc 55) (r : ready s 46) :
    ∃ t, Steps Sign.image s 8 8 t ∧ t.pc = pc 63 ∧
      t.getReg .x19 = BitVec.ofNat 64 altBuf ∧ t.getReg .x20 = BitVec.ofNat 64 firstBuf ∧
      t.getReg .x30 = BitVec.ofNat 64 (pos 45) ∧ t.getReg .x8 = addr 45 ∧
      t.getReg .x9 = BitVec.ofNat 64 45 ∧ t.getReg .x3 = 131#64 ∧
      RegsPreserved [.x3,.x8,.x9,.x19,.x20,.x30] s t ∧ t.mem = s.mem := by
  have e := run 55 8 go (by decide) s hp trivial
  refine ⟨_,e,rfl,rfl,rfl,rfl,?_,?_,rfl,SymState.regsPreserved rfl _ _,rfl⟩
  · change s.getReg .x8 + 18446744073709551608#64 = _
    rw [r.1];rfl
  · change s.getReg .x9 + 18446744073709551615#64 = _
    rw [r.2.1];rfl

namespace Batch
def swaps := [Reg.x6,.x8,.x9,.x19,.x20,.x30]
structure Switched (s : MachineState) (p : Batch) (t : MachineState) : Prop where
  start : t.pc = if p.layer = 0 then pc 217 else pc 63
  src : t.getReg .x19 = BitVec.ofNat 64 p.dst
  dst : t.getReg .x20 = BitVec.ofNat 64 p.src
  slot : t.getReg .x30 = BitVec.ofNat 64 (8192+32*p.layer)
  ptr : t.getReg .x8 = BitVec.ofNat 64 (5176+8*p.layer)
  idx : t.getReg .x9 = BitVec.ofNat 64 p.layer + 18446744073709551615#64
  reg : RegsPreserved swaps s t
  mem : t.mem = s.mem

theorem branch : ∀ j : Fin 46,
    (if !(BitVec.slt (BitVec.ofNat 64 j.val + 18446744073709551615#64) 0#64) then pc 63 else pc 217)
      = if j.val = 0 then pc 217 else pc 63 := by decide +kernel

theorem moveBuffers {p : Batch} {s : MachineState} (h : LoopAt p p.width s)
    (x : s.getReg .x9 = BitVec.ofNat 64 p.layer) (y : s.getReg .x8 = addr p.layer) (w : p.slot = pos p.layer) :
    ∃ t, Steps Sign.image s 8 8 t ∧ Switched s p t := by
  have e := run 209 8 switchRow (by decide) s (h.pos.trans (if_neg (by omega))) trivial
  refine ⟨_,e,?_,?_,h.src,?_,?_,?_,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [Result.toState_pc,switchRow.res,E.eval,BinOp.eval,CmpOp.eval,x]
    exact branch ⟨p.layer,p.hl⟩
  · change s.getReg .x20 - (s.getReg .x21 <<< (5:Nat)) = _
    rw [h.dst,h.width,Tree.shl_ofNat,out,BitVec.ofNat_add,show 2^5=32 from rfl]
    exact add_sub_cancel_right _ _
  · change s.getReg .x30 + 18446744073709551584#64 = _
    rw [h.slot,w,pos,show 8224+32*p.layer = 8192+32*p.layer+32 by omega,
      BitVec.ofNat_add (x:=8192+32*p.layer),BitVec.add_assoc,show BitVec.ofNat 64 32 + 18446744073709551584#64 = 0#64 from rfl,
      BitVec.add_zero]
  · change s.getReg .x8 + 18446744073709551608#64 = _
    rw [y,addr,show 5184+8*p.layer=5176+8*p.layer+8 by omega,
      BitVec.ofNat_add (x:=5176+8*p.layer),BitVec.add_assoc,show BitVec.ofNat 64 8 + 18446744073709551608#64=0#64 from rfl,
      BitVec.add_zero]
  · change s.getReg .x9 + 18446744073709551615#64 = _
    rw [x]
#print axioms moveBuffers
end Batch
end Alias29.Images.Ring
