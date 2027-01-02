import Alias29RingChild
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

def loadClob := [Reg.x6,.x7,.x13,.x14,.x15,.x16,.x17,.x18,.x28]
def Here (s : MachineState) (base j : Nat) (x : Node) :=
  Valid (base+j*32) ∧ AtNode s (base+j*32) x

theorem childAddr {s : MachineState} {j base : Nat} {r : Reg}
    (b : s.getReg .x19 = BitVec.ofNat 64 base)
    (h : s.getReg r = BitVec.ofNat 64 j) :
    s.getReg .x19 + (s.getReg r <<< (5:Nat)) = BitVec.ofNat 64 (base+j*32) := by
  rw [b,h,Tree.shl_ofNat,BitVec.ofNat_add]
  rfl
theorem addrAcc {a : Nat} (h : Valid a) :
    accessValid (BitVec.ofNat 64 a) 8 = true ∧
    accessValid (BitVec.ofNat 64 (a+8)) 8 = true ∧ accessValid (BitVec.ofNat 64 (a+16)) 8 = true := by
  obtain ⟨x,y⟩ := h
  exact ⟨Pre.accN0 (by omega) (by omega),Pre.accN0 (by omega) (by omega),Pre.accN0 (by omega) (by omega)⟩

theorem getChildren {s : MachineState} {base i j : Nat} {x y : Node} (hp : s.pc = pc 125)
    (b : s.getReg .x19 = BitVec.ofNat 64 base) (l : s.getReg .x6 = BitVec.ofNat 64 i)
    (r : s.getReg .x7 = BitVec.ofNat 64 j) (a : Here s base i x) (d : Here s base j y) :
    ∃ t, Steps Sign.image s 11 11 t ∧ t.pc = pc 136 ∧
      NodeRegs t .x13 .x14 .x15 x ∧ NodeRegs t .x16 .x17 .x18 y ∧
      t.getReg .x28 = s.getReg .x4 + s.getReg .x24 ∧
      RegsPreserved loadClob s t ∧ t.mem = s.mem := by
  have e := childAddr b l
  have f := childAddr b r
  obtain ⟨a1,a2,a3⟩ := addrAcc a.1
  obtain ⟨d1,d2,d3⟩ := addrAcc d.1
  have g := run 125 11 loadPair (by decide) s hp (by
    simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, loadPair.res, and_true, true_and]
    simp only [show (5#64).toNat%64 = 5 from rfl,e,f,bv_ofNat_add,BitVec.add_zero,a1,a2,a3,d1,d2,d3,and_self])
  refine ⟨_,g,rfl,?_,?_,rfl,SymState.regsPreserved rfl _ _,rfl⟩
  · simp only [NodeRegs,Result.toState_getReg,loadPair.res,E.eval,RegFile.get,BinOp.eval,
      show (5#64).toNat%64 = 5 from rfl,e,BitVec.add_zero]
    exact a.2
  · simp only [NodeRegs,Result.toState_getReg,loadPair.res,E.eval,RegFile.get,BinOp.eval,
      show (5#64).toNat%64 = 5 from rfl,f,BitVec.add_zero]
    exact d.2
#print axioms getChildren
end Alias29.Images.Ring
