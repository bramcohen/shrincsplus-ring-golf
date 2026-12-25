import ChainDigitCalls
import VerificationChainCalls

/-! A concrete caller for the reference routine. The clipped first
HT3 digit has endpoint 41. Test both zero and two steps from a node
with bit 128 set. The image returns to a halt, which may succeed or
reject depending on x10. This tests execution and charging only. -/

namespace Alias29.U2752.ChainDigit.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open VerifyChains.Whole
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 500000

/-- LUI x13, set x12, set start and count, JAL x1,+12,
set halt mode and ECALL. RET returns to the mode setter. -/
def image (skip : Bool) : Image :=
  ⟨[0x000036b7, 0x00100613, if skip then 0x02900793 else 0x02700793,
    if skip then 0x00000813 else 0x00200813, 0x00c000ef, 0x00100293, 0x73] ++ code, []⟩

def p : Address := ⟨3, 0, 0, 0⟩
def x : Node := BitVec.ofNat 129 (2^128)
def st (skip : Bool) : Nat := if skip then 41 else 39
def d (skip : Bool) : Nat := if skip then 0 else 2

def setup1 := execInstrBr initialMachine (.LUI .x13 3)
def setup2 := execInstrBr setup1 (.ADDI .x12 .x0 1)
def setup3 (skip : Bool) := execInstrBr setup2 (.ADDI .x15 .x0 (BitVec.ofNat 12 (st skip)))
def setup4 (skip : Bool) := execInstrBr (setup3 skip) (.ADDI .x16 .x0 (BitVec.ofNat 12 (d skip)))
def site (skip : Bool) := execInstrBr (setup4 skip) (.JAL .x1 12)
def halt (t : MachineState) := execInstrBr t (.ADDI .x5 .x0 1)
def next (skip : Bool) (y : Node) (v : MachineState) :=
  ∃ t, Output (site skip) y t ∧ v = halt t

theorem invoke (skip : Bool) :
    Call (image skip) initialMachine (ideal p (st skip) (d skip) x) id (next skip) (d skip) 6 := by
  have args : Args (site skip) p (st skip) (d skip) x := by
    cases skip <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  have hc : CodeAt (image skip) (site skip).pc code := by
    apply CodeAt.of_take <;> cases skip <;> decide +kernel
  have start : Steps (image skip) initialMachine 5 5 (site skip) := by
    have f1 : fetch (image skip) initialMachine = some (.base (.LUI .x13 3)) := by cases skip <;> rfl
    have f2 : fetch (image skip) setup1 = some (.base (.ADDI .x12 .x0 1)) := by cases skip <;> rfl
    have f3 : fetch (image skip) setup2 = some (.base (.ADDI .x15 .x0 (BitVec.ofNat 12 (st skip)))) :=
      by cases skip <;> rfl
    have f4 : fetch (image skip) (setup3 skip) = some (.base (.ADDI .x16 .x0 (BitVec.ofNat 12 (d skip)))) :=
      by cases skip <;> rfl
    have f5 : fetch (image skip) (setup4 skip) = some (.base (.JAL .x1 12)) := by cases skip <;> rfl
    have s1 : Steps (image skip) initialMachine 1 1 setup1 := .step f1 rfl (.refl _)
    have s2 : Steps (image skip) setup1 1 1 setup2 := .step f2 rfl (.refl _)
    have s3 : Steps (image skip) setup2 1 1 (setup3 skip) := .step f3 rfl (.refl _)
    have s4 : Steps (image skip) (setup3 skip) 1 1 (setup4 skip) := .step f4 rfl (.refl _)
    exact (((s1.trans s2).trans s3).trans s4).trans (Steps.of_jal_ra f5)
  refine call hc args (by cases skip <;> decide) start (by decide) ?_
  intro t y out
  have op : fetch (image skip) t = some (.base (.ADDI .x5 .x0 1)) := by
    rw [fetch, out.pc]
    cases skip <;> rfl
  exact ⟨1, 1, halt t, .step op rfl (.refl _), le_rfl, t, out, rfl⟩

/-- Use the 26-cycle whole-call allowance plus six caller cycles
and one halt cycle. Every hash reaches an exit. -/
theorem path (skip : Bool) (h : Hash) :
    VerifyStages.Across (image skip) h initialMachine (d skip) (26 + 21*d skip + 6 + 1) := by
  have exit : ∀ t y, next skip y t → Terminal (image skip) t (pure y) 1 0 1 := by
    rintro t y ⟨s, out, rfl⟩
    apply Terminal.halt _ rfl
    rw [fetch, show (halt s).pc = s.pc + 4 by rfl, out.pc]
    cases skip <;> rfl
  exact (VerifyChains.Whole.finish (post := next skip) (rest := pure) (invoke skip).run exit).across h

#print axioms invoke
#print axioms path
end Alias29.U2752.ChainDigit.Example
