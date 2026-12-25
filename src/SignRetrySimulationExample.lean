import SignRetrySimulation

/-! Eight RV64 instructions exercising skip, retry, then issue on the
last attempt and last slot. The issue executes a HASH before HALT. -/

namespace Alias29.SignRetry.Machine.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.SignLoop Alias29.U2752.Issued
set_option autoImplicit false

def visit : Visit Nat Unit
  | _, _, 0, _ => .skip 1
  | _, _, 1, _ => .retry 2
  | _, _, _, _ => .issue

theorem boundaries :
    exhausted visit 3 2 0 (fun _ => ()) = false ∧
    exhausted visit 2 2 0 (fun _ => ()) = true ∧
    exhausted visit 3 1 0 (fun _ => ()) = true ∧
    exhausted visit 0 2 2 (fun _ => ()) = true ∧
    exhausted visit 3 0 2 (fun _ => ()) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def image : Image :=
  ⟨[0x00300993,               -- set the scan limit to 3
    0x00190913,               -- skip, increment x18
    0x00190913, 0x001a0a13,   -- retry, increment x18 and x20
    0x04000593, 0x73,         -- HASH one block
    0x00100293, 0x73], []⟩    -- HALT with x10 = 0

def counters : Registers := ⟨.x18, .x19, .x20⟩
private def first := execInstrBr initialMachine (.ADDI .x19 .x0 3)
private def second := execInstrBr first (.ADDI .x18 .x18 1)
private def third := execInstrBr (execInstrBr second (.ADDI .x18 .x18 1)) (.ADDI .x20 .x20 1)
private def call := execInstrBr third (.ADDI .x11 .x0 64)

private inductive Ready : Nat → MachineState → Prop where
  | start : Ready 0 first
  | skipped : Ready 1 second
  | retried : Ready 2 third

private theorem add {s : MachineState} (rd rs : Reg) (n : BitVec 12)
    (op : fetch image s = some (.base (.ADDI rd rs n))) :
    Steps image s 1 1 (execInstrBr s (.ADDI rd rs n)) :=
  .step op rfl (.refl _)

private theorem issue (h : Hash) : Path h image False (Halt image) third := by
  have q : QueryAt image (hashInput call) call := ⟨rfl, rfl, rfl, rfl⟩
  let reply := writeHash call (h (hashInput call))
  have pc : reply.pc = 4120#64 := rfl
  have endPC : (execInstrBr reply (.ADDI .x5 .x0 1)).pc = 4124#64 := rfl
  refine .steps (add .x11 .x0 64 rfl) (.hash q ?_)
  change Path h image False (Halt image) reply
  refine .steps (add .x5 .x0 1 (by rw [fetch, pc]; rfl)) (.next ?_)
  exact ⟨by rw [fetch, endPC]; rfl, rfl, rfl⟩

theorem simulation (h : Hash) :
    Simulates image h counters 3 2 visit 0 initialMachine := by
  refine ⟨Ready, ?_, fun _ => .steps (add .x19 .x0 3 rfl) (.next (.inr ?_))⟩
  · intro n _ k _ x u ready _ _
    cases ready with
    | start =>
      exact .steps (add .x18 .x18 1 rfl) (.next (.inr ⟨.skipped, rfl, rfl, rfl⟩))
    | skipped =>
      exact .steps (add .x18 .x18 1 rfl) (.steps (add .x20 .x20 1 rfl)
        (.next (.inr ⟨.retried, rfl, rfl, rfl⟩)))
    | retried => exact (issue h).bind fun _ ok => .next (.inl ok)
  · exact ⟨.start, rfl, rfl, rfl⟩

theorem succeeds (h : Hash) : Path h image False (Halt image) initialMachine :=
  (simulation h).issue (by decide) boundaries.1

#print axioms boundaries
#print axioms succeeds
end Alias29.SignRetry.Machine.Example
