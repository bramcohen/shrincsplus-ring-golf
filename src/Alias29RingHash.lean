import Alias29RingResult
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
