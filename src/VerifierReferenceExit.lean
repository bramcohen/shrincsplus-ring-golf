import VerifierReferenceChildren
import VerifierLimits2752
import Images2752
import ExecuteUnfinished

/-! A fixed-HASH execution agrees with a reference key. Failure
includes a missing candidate and a computed key unequal to the input.
On success the number of charged blocks is exact. -/
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp
open Verifier.LayerBudget (close remaining_proved limits_proved)
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1200000

/-- Specialize the all-input resource proof to the submitted images. -/
theorem images2752_verify_run (h : Hash) (input : ShrincsGolf.Input images2752.sizes .verify) :
    let r := evalWithAnswerFn h (images2752.run .verify input)
    r.compressions ≤ 2257 ∧ r.cycles ≤ 502029 := by
  have limits := limits_proved Keygen.Image2752.image Signer.image
  refine ⟨?_,limits.1 h input⟩
  rw [images2752.run_compressions]
  exact ((close (remaining_proved Keygen.Image2752.image Signer.image) h input).sound CYCLE_LIMIT).1

theorem images2752_verify_finished (h : Hash) (input : ShrincsGolf.Input images2752.sizes .verify) :
    (evalWithAnswerFn h (Riscv.execute (images2752.image .verify) CYCLE_LIMIT
      (initialState images2752 .verify input))).exit ≠ .unfinished := by
  intro bad
  have lim : (evalWithAnswerFn h (images2752.run .verify input)).cycles < CYCLE_LIMIT :=
    (limits_proved Keygen.Image2752.image Signer.image).2.2.2 h input
  rw [images2752.run_cycles] at lim
  exact lim.not_ge (execute_unfinished_steps_le _ _ _ _ bad)

#print axioms images2752_verify_run
#print axioms images2752_verify_finished
end Alias29.U2752

namespace Alias29.U2752.Verifier.Reference
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv (evaluated_execute_split resume_of_ne)
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1200000

structure Agrees (pk : PublicKey) (key : Option PublicKey) (blocks : Nat)
    (r : Execution) : Prop where
  success : r.exit = .success ↔ key = some pk
  failure : r.exit = .failure ↔ key ≠ some pk
  status : r.state.getReg .x10 = if r.exit = .success then 0 else 1
  count : key = some pk → r.compressions = blocks

def Finishes (h : Hash) (s : MachineState) (pk : PublicKey)
    (key : Option PublicKey) (blocks : Nat) : Prop :=
  ∃ i, ∀ fuel, Agrees pk key blocks (evalWithAnswerFn h (Riscv.execute image (fuel+i) s))

variable {h : Hash} {s t : MachineState} {key : Option PublicKey} {pk : PublicKey}
  {n i o b c : Nat}

theorem failure (status : t.getReg .x10 = 1)
    (run : ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+i) s) =
      ⟨.failure,t,c,b⟩) : Finishes h s pk none n := by
  refine ⟨i,fun fuel => ?_⟩
  rw [run]
  exact ⟨by simp,by simp,status,by simp⟩

theorem Finishes.prepend (last : Finishes h t pk key n) (run : Unary.Run h s t i o b) :
    Finishes h s pk key (b+n) := by
  obtain ⟨j,finish⟩ := last
  refine ⟨j+i,fun fuel => ?_⟩
  rw [← Nat.add_assoc,run.execute]
  have a := finish fuel
  exact ⟨a.success,a.failure,a.status,fun ok => congrArg (b + ·) (a.count ok)⟩

/-- The existing all-input cycle theorem rules out a timeout. Splitting
the execution at the contest limit then removes the extra fuel. -/
theorem Finishes.at_cutoff (last : Finishes h s pk key n)
    (done : (evalWithAnswerFn h (Riscv.execute image CYCLE_LIMIT s)).exit ≠ .unfinished) :
    Agrees pk key n (evalWithAnswerFn h (Riscv.execute image CYCLE_LIMIT s)) := by
  obtain ⟨i,endRun⟩ := last
  have out := endRun CYCLE_LIMIT
  rw [evaluated_execute_split,resume_of_ne _ _ done] at out
  exact out

#print axioms failure
#print axioms Finishes.prepend
#print axioms Finishes.at_cutoff
end Alias29.U2752.Verifier.Reference
