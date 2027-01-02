import Alias29RingStart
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

structure WriteTo (s : MachineState) (a i w : Nat) : Prop where
  data : Valid a
  bound : w ≤ 2049
  lt : i < w
  dst : s.getReg .x20 = BitVec.ofNat 64 a
  width : s.getReg .x21 = BitVec.ofNat 64 w
  pos : s.getReg .x22 = BitVec.ofNat 64 i

structure Committed (s t : MachineState) (a i w : Nat) (x : Node) : Prop where
  pcNext : t.pc = if i+1 < w then pc 91 else pc 209
  addr : t.getReg .x20 = BitVec.ofNat 64 (a+32)
  inc : t.getReg .x22 = BitVec.ofNat 64 (i+1)
  regs : RegsPreserved [.x20,.x22] s t
  word : Written s t a True x

theorem saveFinal {s : MachineState} {a i w : Nat} {x : Node} (pc0 : s.pc = pc 203)
    (d : WriteTo s a i w) (u : NodeRegs s .x13 .x14 .x15 x) :
    ∃ t, Steps Sign.image s 6 6 t ∧ Committed s t a i w x := by
  obtain ⟨v,wb,ib,dt,dd,di⟩ := d
  obtain ⟨v0,v1,v2⟩ := addrAcc v
  have r := run 203 6 commit (by decide) _ pc0 (by
    simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, commit.res, and_true, true_and]
    simp only [dt,bv_ofNat_add,BitVec.add_zero,v0,v1,v2,and_self])
  refine ⟨_,r,?_,?_,?_,SymState.regsPreserved rfl s _,valueWrite trivial v ?_⟩
  · change (if (s.getReg .x22+1#64).ult (s.getReg .x21) then pc 91 else pc 209) = _
    simp only [di,dd,BitVec.ult,BitVec.toNat_add,BitVec.toNat_ofNat,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  · change s.getReg .x20 + 32#64 = _
    rw [dt,BitVec.ofNat_add]
  · change s.getReg .x22 + 1#64 = _
    rw [di,BitVec.ofNat_add]
  · intro z
    obtain ⟨x0,x1,x2⟩ := u
    simp only [Result.toState_getMem,commit.res,memEval,Addr.eval,E.eval,dt,bv_ofNat_add,BitVec.add_zero,x0,x1,x2]
    rfl
#print axioms saveFinal
end Alias29.Images.Ring
