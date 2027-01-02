import Alias29RingWidth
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

def capW (x : Word) : Word := (extractByte x 5).zeroExtend 64 <<< (8:Nat)
def baseW (j : Nat) : Word := (BitVec.ofNat 64 j <<< (26:Nat)) + 256#64
def wantW (j : Nat) (x : Word) : Word :=
  ((extractHalfword x 1).zeroExtend 64 <<< (14:Nat)) + baseW j +
    ((extractByte x 6).zeroExtend 64 <<< (8:Nat))
def guardW (j : Nat) (x q : Word) : Word :=
  ((extractHalfword x 0).zeroExtend 64 <<< (14:Nat)) + baseW j +
    (((extractByte q 6).zeroExtend 64 + 13#64) <<< (8:Nat))
def cfg := [Reg.x6,.x22,.x24,.x25,.x26,.x27,.x29,.x31]
theorem mainSetup {s : MachineState} {j : Nat} {x : Word} (hj : j < 46) (hp : s.pc = pc 70)
    (u : s.getReg .x8 = addr j) (v : s.getReg .x9 = BitVec.ofNat 64 j) (d : s.getMem (addr j) = x) :
    ∃ t, Steps Sign.image s 14 14 t ∧ t.pc = (if j=45 then pc 84 else pc 91) ∧
      t.getReg .x22 = 0#64 ∧ t.getReg .x24 = capW x ∧ t.getReg .x27 = baseW j ∧
      t.getReg .x29 = wantW j x ∧ t.getReg .x31 = 0#64 ∧ RegsPreserved cfg s t ∧ t.mem = s.mem := by
  have e := run 70 14 configure (by decide) s hp (by
    simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, configure.res, and_true, true_and]
    simp only [u,aligned j hj,true_and,and_true]
    repeat' first | apply And.intro | exact valid j hj _ _ (by decide) (by decide))
  refine ⟨_,e,?_,rfl,?_,?_,?_,rfl,SymState.regsPreserved rfl _ _,rfl⟩
  · change (if !(s.getReg .x9 == 45#64) then pc 91 else pc 84) = _
    rw [v]
    by_cases h : j=45
    · subst j;rfl
    · rw [if_neg h,if_pos]
      simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
      exact Pre.ofNat_ne (b:=45) (by omega) (by decide) h
  all_goals
    simp only [Result.toState_getReg,configure.res,RegFile.get,E.eval,UnOp.eval,BinOp.eval,LoadKind.fromWord,u,v,d,BitVec.add_zero,capW,wantW,baseW,BitVec.add_assoc] <;> rfl
theorem guardSetup {s : MachineState} {x q : Word} (hp : s.pc = pc 84)
    (u : s.getReg .x8 = addr 45) (v : s.getReg .x10 = 4096#64) (z : s.getReg .x27 = baseW 45)
    (d : s.getMem (addr 45) = x) (r : s.getMem 5160#64 = q) :
    ∃ t, Steps Sign.image s 7 7 t ∧ t.pc = pc 91 ∧ t.getReg .x31 = guardW 45 x q ∧
      RegsPreserved [.x6,.x26,.x31] s t ∧ t.mem = s.mem := by
  have e := run 84 7 lastRow (by decide) s hp (by
    simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, lastRow.res, and_true, true_and]
    rw [u,v];decide)
  refine ⟨_,e,rfl,?_,SymState.regsPreserved rfl _ _,rfl⟩
  simp only [Result.toState_getReg,lastRow.res,RegFile.get,E.eval,UnOp.eval,BinOp.eval,LoadKind.fromWord,u,v,d,z,
    BitVec.add_zero,show 4096#64 + 1064#64=5160#64 from rfl,r,guardW] <;> rfl
#print axioms mainSetup
#print axioms guardSetup
end Alias29.Images.Ring
