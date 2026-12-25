import VerificationFixedHash
import Alias29Query

/-! A small interpreter test for the fixed-hash rule. Two calls read
the same 64 bytes at address zero and write their answers at address 64.
The branch compares the low words. With one fixed hash they must agree.
The example starts after argument setup and exits by a fetch miss. -/

namespace Alias29.U2752.RepeatedExample
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

-- HASH, LD x6,64(x0), HASH, LD x7,64(x0), BEQ x6,x7,+8, HASH
def image : Image := ⟨[0x73, 0x04003303, 0x73, 0x04003383, 0x00730463, 0x73], []⟩
def initial : MachineState := (initialMachine.setReg .x11 64).setReg .x12 64
def saved (a : BitVec 256) := execInstrBr (writeHash initial a) (.LD .x6 .x0 64)
def loaded (a b : BitVec 256) := execInstrBr (writeHash (saved a) b) (.LD .x7 .x0 64)
def branch (a b : BitVec 256) := execInstrBr (loaded a b) (.BEQ .x6 .x7 8)

theorem repeated (a : BitVec 256) : hashInput (saved a) = hashInput initial := by
  have eq : hashInput initial = ShrincsGolfCandidate.S2795.Wire.mkQuery 1 (by decide) (fun _ => 0) :=
    hashInput_eq_mkQuery initial 0 1 (by decide) _ rfl rfl (by decide) (by decide)
      (by intro i _; rfl)
  rw [eq]
  refine hashInput_eq_mkQuery (saved a) 0 1 (by decide) _ rfl rfl (by decide) (by decide) ?_
  intro i hi
  change i < 8 at hi
  interval_cases i <;> rfl

theorem branches (a : BitVec 256) :
    fetch image (branch a a) = none := by
  have same : (loaded a a).getReg .x6 = (loaded a a).getReg .x7 := rfl
  unfold branch
  simp only [execInstrBr, same, beq_self_eq_true, if_true]
  rw [fetch, show ((loaded a a).setPC ((loaded a a).pc + signExtend13 8)).pc = 0x1018 by rfl]
  rfl

/-- The prefix through the second call costs two blocks. The whole
path costs at most those two blocks and three ordinary cycles. -/
theorem fixed (h : Hash) :
    (evalWithAnswerFn h (execute image 3 initial)).compressions = 2 ∧
    FixedSegment image h (fun _ => False) initial 2 3 := by
  let a := h (hashInput initial)
  have f₁ : fetch image (writeHash initial a) = some (.base (.LD .x6 .x0 64)) := by
    rw [fetch, show (writeHash initial a).pc = 0x1004 by rfl]
    rfl
  have op₁ : ordinaryStep (writeHash initial a) (.base (.LD .x6 .x0 64)) = some (saved a) := by
    have valid : memoryArgumentsValid (writeHash initial a) (.LD .x6 .x0 64) = true := by
      change accessValid (0#64 + signExtend12 64) 8 = true
      decide +kernel
    simp [ordinaryStep, saved]
    exact valid
  have f₂ : fetch image (saved a) = some (.base .ECALL) := by
    rw [fetch, show (saved a).pc = 0x1008 by rfl]
    rfl
  have f₃ : fetch image (writeHash (saved a) a) = some (.base (.LD .x7 .x0 64)) := by
    rw [fetch, show (writeHash (saved a) a).pc = 0x100c by rfl]
    rfl
  have op₃ : ordinaryStep (writeHash (saved a) a) (.base (.LD .x7 .x0 64)) =
      some (loaded a a) := by
    have valid : memoryArgumentsValid (writeHash (saved a) a) (.LD .x7 .x0 64) = true := by
      change accessValid (0#64 + signExtend12 64) 8 = true
      decide +kernel
    simp [ordinaryStep, loaded]
    exact valid
  have f₄ : fetch image (loaded a a) = some (.base (.BEQ .x6 .x7 8)) := by
    rw [fetch, show (loaded a a).pc = 0x1010 by rfl]
    rfl
  have op₄ : ordinaryStep (loaded a a) (.base (.BEQ .x6 .x7 8)) = some (branch a a) := rfl
  have ld6 : Steps image (writeHash initial a) 1 1 (saved a) := .step f₁ op₁ (.refl _)
  have ld7 : Steps image (writeHash (saved a) a) 2 2 (branch a a) :=
    .step f₃ op₃ (.step f₄ op₄ (.refl _))
  have valid : hashArgumentsValid (saved a) = true := by
    unfold hashArgumentsValid
    rw [show (saved a).getReg .x10 = 0 by rfl, show (saved a).getReg .x11 = 64 by rfl,
      show (saved a).getReg .x12 = 64 by rfl]
    decide +kernel
  have f₀ : fetch image initial = some (.base .ECALL) := rfl
  constructor
  · rw [execute_hash 2 f₀ rfl rfl, evalWithAnswerFn_bind, evalWithAnswerFn_map]
    change 1 + (evalWithAnswerFn h (execute image 2 (writeHash initial a))).compressions = 2
    rw [execute_ordinary 1 f₁ op₁, evalWithAnswerFn_map]
    simp only [Execution.charge, Nat.zero_add]
    rw [execute_hash 0 f₂ rfl valid, evalWithAnswerFn_bind, evalWithAnswerFn_map, repeated]
    rfl
  refine FixedSegment.hash (b := 1) f₀ rfl rfl (.steps (o := 2) ld6 ?_)
  have tail : FixedSegment image h (fun _ => False)
      (writeHash (saved a) (h (hashInput (saved a)))) 0 2 := by
    rw [repeated]
    exact .steps ld7 (.closed (.miss (branches a)))
  have full := FixedSegment.hash f₂ rfl valid tail
  rw [repeated] at full
  exact full

/-- Feeding 0 and 1 to the two writes reaches a third
valid HASH. No single hash can give these two answers. -/
theorem mismatched_answers : fetch image (branch 0 1) = some (.base .ECALL) ∧
    (branch 0 1).getReg .x5 = 0 ∧ hashArgumentsValid (branch 0 1) = true :=
  ⟨rfl,rfl,rfl⟩

#print axioms repeated
#print axioms branches
#print axioms fixed
#print axioms mismatched_answers
end Alias29.U2752.RepeatedExample
