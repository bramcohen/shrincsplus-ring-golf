import Alias29RingTrigger
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
section
def seedVal (a : BitVec 256) : Node := (a.extractLsb' 0 128).zeroExtend 129
def nextVal (wide : Bool) := if wide then step1NodeOf else chainNodeOf
def radix (wide : Bool) : Word := if wide then 135#64 else 131#64

theorem seedParts (a : BitVec 256) :
    nodeLo0 (seedVal a) = a.extractLsb' 0 64 ∧
    nodeLo1 (seedVal a) = a.extractLsb' 64 64 ∧
    hi (seedVal a) = 0#64 := by
  have small : (seedVal a).toNat = a.toNat % 2^128 := by
    simp only [seedVal,BitVec.toNat_setWidth,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
    omega
  refine ⟨?_,?_,?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [nodeLo0,BitVec.extractLsb'_toNat,small,Nat.shiftRight_zero]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [nodeLo1,BitVec.extractLsb'_toNat,small,Nat.shiftRight_eq_div_pow]
    omega
  · simp only [hi,nodeHiBit,BitVec.getLsbD,small,Nat.testBit_eq_decide_div_mod_eq]
    split
    · next e => simp only [decide_eq_true_eq] at e;omega
    · rfl

theorem nextParts (wide : Bool) (a : BitVec 256) :
    let q := rv64_remu (a.extractLsb' 128 64) (radix wide)
    nodeLo0 (nextVal wide a) = a.extractLsb' 0 64 ∧
    nodeLo1 (nextVal wide a) = (((a.extractLsb' 64 64) <<< (7:Nat)) >>> (7:Nat)) ||| (q <<< (57:Nat)) ∧
    hi (nextVal wide a) = q >>> (7:Nat) := by
  cases wide
  · exact chainNodeOf_parts a
  · exact step1NodeOf_parts a

def outClob := [Reg.x3,.x6,.x7,.x13,.x14,.x15]
structure Captured (s : MachineState) (hdr : Word) (wide : Bool) (j aux : Nat)
    (t : MachineState) (x : Node) (c : ExecCost) : Prop where
  pos : t.pc = pc 193
  port : Port t hdr
  frame : MemEqOutside Pk.hashBufRange s t
  regs : RegsPreserved outClob s t
  rad : t.getReg .x3 = radix wide
  node : NodeRegs t .x13 .x14 .x15 x
  cost : c = ⟨j,aux+130,1,1⟩

variable {s t : MachineState} {a : BitVec 256} {hdr : Word} {i k : Nat} {c : ExecCost}
theorem keep (h : Reply s hdr i k t a c) {v : MachineState} (r : RegsPreserved outClob t v)
    (m : ∀ z, v.getMem z = t.getMem z) :
    Port v hdr ∧ MemEqOutside Pk.hashBufRange s v ∧ RegsPreserved outClob s v := by
  obtain ⟨aa,bb,cc,dd,ee,ff⟩ := h.port
  refine ⟨⟨(r _ (by decide)).trans aa,(r _ (by decide)).trans bb,(r _ (by decide)).trans cc,
    (r _ (by decide)).trans dd,(m _).trans ee,(m _).trans ff⟩,
    fun z hz => (m _).trans (h.frame z hz),?_⟩
  intro z hz
  exact (r z hz).trans (h.regs z (by simp only [outClob,puts,List.mem_cons,List.not_mem_nil,or_false] at *;tauto))

theorem donePair (h : Reply s hdr 158 21 t a c) (rad : s.getReg .x3 = 131#64) :
    ∃ v, Steps Sign.image t 10 13 v ∧ Captured s hdr false 32 34 v (chainNodeOf a) (c.add ⟨10,13,0,0⟩) := by
  have m := run 158 10 getPair (by decide) t h.pos (by simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, getPair.res, and_true, true_and];rw [h.port.dst];decide)
  obtain ⟨u,w,z⟩ := keep h (v:=getPair.res.toState t)
    (SymState.regsPreserved rfl _ _) (SymState.memEq_of_nil rfl _ _)
  have r := (h.regs .x3 (by decide)).trans rad
  refine ⟨_,m,rfl,u,w,z,r,?_,by rw [h.cost];rfl⟩
  obtain ⟨x,y,b⟩ := chainNodeOf_parts a
  simp [NodeRegs,Result.toState_getReg,getPair.res,RegFile.get,E.eval,BinOp.eval,
    h.port.dst,h.lo,h.mid,h.high,r,x,y,b]
theorem doneOne {wide : Bool} (h : Reply s hdr 183 13 t a c) (rad : s.getReg .x3 = radix wide) :
    ∃ v, Steps Sign.image t 10 13 v ∧ Captured s hdr false 24 26 v (nextVal wide a) (c.add ⟨10,13,0,0⟩) := by
  have m := run 183 10 getOne (by decide) t h.pos (by simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, getOne.res, and_true, true_and];rw [h.port.dst];decide)
  obtain ⟨u,w,z⟩ := keep h (v:=getOne.res.toState t)
    (SymState.regsPreserved rfl _ _) (SymState.memEq_of_nil rfl _ _)
  have r := (h.regs .x3 (by decide)).trans rad
  refine ⟨_,m,rfl,u,w,z,rfl,?_,by rw [h.cost];rfl⟩
  obtain ⟨x,y,b⟩ := nextParts wide a
  unfold hi at b
  simp [NodeRegs,Result.toState_getReg,getOne.res,RegFile.get,E.eval,BinOp.eval,
    h.port.dst,h.lo,h.mid,h.high,r,x,y,b]
theorem doneSeed (h : Reply s hdr 114 13 t a c) :
    ∃ v, Steps Sign.image t 5 5 v ∧ Captured s hdr true 19 18 v (seedVal a) (c.add ⟨5,5,0,0⟩) := by
  have m := run 114 10 getSeed (by decide) t h.pos (by simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, getSeed.res, and_true, true_and];rw [h.port.dst];decide)
  obtain ⟨u,w,z⟩ := keep h (v:=getSeed.res.toState t)
    (SymState.regsPreserved rfl _ _) (SymState.memEq_of_nil rfl _ _)
  refine ⟨_,m,rfl,u,w,z,rfl,?_,by rw [h.cost];rfl⟩
  obtain ⟨x,y,b⟩ := seedParts a
  unfold hi at b
  simp [NodeRegs,Result.toState_getReg,getSeed.res,RegFile.get,E.eval,BinOp.eval,
    h.port.dst,h.lo,h.mid,h.high,x,y,b]
#print axioms donePair
#print axioms doneOne
#print axioms doneSeed
end

variable {s : MachineState} {hdr : Word} {x y : Node}

def absorb (f : BitVec 256 → Node) (hdr serial : Word) (x y : Node) :=
  f <$> hQuery (ringQ hdr serial x y)
theorem absorbPair (p : Port s hdr)
    (a : NodeRegs s .x13 .x14 .x15 x) (b : NodeRegs s .x16 .x17 .x18 y)
    (hp : s.pc = pc 136) (rad : s.getReg .x3 = 131#64) :
    SimRun Sign.image s (absorb chainNodeOf hdr (s.getReg .x28) x y) 32 (Captured s hdr false 32 34) := by
  refine SimRun.then_steps_var (M:=10) (SimRun.map chainNodeOf (pairRun p a b hp)) ?_
  rintro t v c ⟨u,h,rfl⟩ _
  obtain ⟨z,r,w⟩ := donePair h rad
  exact ⟨_,_,_,le_rfl,r,w⟩

theorem absorbSeed (p : Port s hdr) (a : NodeRegs s .x13 .x14 .x15 x)
    (hp : s.pc = pc 100) :
    SimRun Sign.image s (absorb seedVal hdr (s.getReg .x28) x 0) 19 (Captured s hdr true 19 18) := by
  refine SimRun.then_steps_var (M:=5) (SimRun.map seedVal (monoRun true p a hp)) ?_
  rintro t v c ⟨u,h,rfl⟩ _
  obtain ⟨z,r,w⟩ := doneSeed h
  exact ⟨_,_,_,le_rfl,r,w⟩

theorem absorbOne {wide : Bool} (p : Port s hdr) (a : NodeRegs s .x13 .x14 .x15 x)
    (hp : s.pc = pc 169) (rad : s.getReg .x3 = radix wide) :
    SimRun Sign.image s (absorb (nextVal wide) hdr (s.getReg .x28) x 0) 24 (Captured s hdr false 24 26) := by
  refine SimRun.then_steps_var (M:=10) (SimRun.map (nextVal wide) (monoRun false p a hp)) ?_
  rintro t v c ⟨u,h,rfl⟩ _
  obtain ⟨z,r,w⟩ := doneOne h rad
  exact ⟨_,_,_,le_rfl,r,w⟩
#print axioms absorbPair
#print axioms absorbSeed
#print axioms absorbOne
end Alias29.Images.Ring
