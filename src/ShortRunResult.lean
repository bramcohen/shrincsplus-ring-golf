import EvaluatedCapFinish
import RunPreservesCost
import RunOutputFailure
import RunOutputExact
import KeygenRunResult
import SignRunResult

/-! UNTESTED. The run of any program read from a shorter execution, avoiding full-fuel evaluation.
For a fuel `a ≤ CYCLE_LIMIT` whose bounded run has cycles strictly below `a`, `capfinish` makes it
the full run, so the run's cycles, compressions and output are those of the `a`-step execution.
Keygen and sign specializations give the exact readback, failure included (no output exactly when
the exit is not success), and both charges. Verify gives output iff the exit is success. A prefix
that ends on a missing instruction never produces an output. -/

namespace ShrincsGolf
open OracleComp ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem Submission.run_eq_short (submission : Submission) (hash : Hash) (program : Program)
    (input : Input submission.sizes program) (a : Nat) (ha : a ≤ CYCLE_LIMIT)
    (hc : (evalWithAnswerFn hash (Riscv.execute (submission.image program) a
      (initialState submission program input))).cycles < a) :
    (evalWithAnswerFn hash (submission.run program input)).cycles =
        (evalWithAnswerFn hash (Riscv.execute (submission.image program) a
          (initialState submission program input))).cycles ∧
      (evalWithAnswerFn hash (submission.run program input)).compressions =
        (evalWithAnswerFn hash (Riscv.execute (submission.image program) a
          (initialState submission program input))).compressions := by
  have h := (evaluated_execute_complete (submission.image program) hash a
    (initialState submission program input) ha hc).2
  rw [Submission.run_cycles, Submission.run_compressions, h]
  exact ⟨rfl, rfl⟩

theorem Submission.keygen_run_short (submission : Submission) (hash : Hash)
    (secretKey : Input submission.sizes .keygen) (pk : Output submission.sizes .keygen)
    (a : Nat) (ha : a ≤ CYCLE_LIMIT)
    (hc : (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) a
      (initialState submission .keygen secretKey))).cycles < a) :
    ((evalWithAnswerFn hash (submission.run .keygen secretKey)).output = some pk ↔
      (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) a
          (initialState submission .keygen secretKey))).exit = .success ∧
        Riscv.readBuffer (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) a
          (initialState submission .keygen secretKey))).state submission.layout.publicKey 16 = pk) ∧
    (evalWithAnswerFn hash (submission.run .keygen secretKey)).compressions =
      (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) a
        (initialState submission .keygen secretKey))).compressions := by
  have h := (evaluated_execute_complete (submission.image .keygen) hash a
    (initialState submission .keygen secretKey) ha hc).2
  refine ⟨?_, (Submission.run_eq_short submission hash .keygen secretKey a ha hc).2⟩
  rw [Submission.run_keygen_output_eq_some_iff]
  simp only [Submission.exec, h]

theorem Submission.sign_run_short (submission : Submission) (hash : Hash)
    (input : Input submission.sizes .sign) (sig : Output submission.sizes .sign)
    (a : Nat) (ha : a ≤ CYCLE_LIMIT)
    (hc : (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) a
      (initialState submission .sign input))).cycles < a) :
    ((evalWithAnswerFn hash (submission.run .sign input)).output = some sig ↔
      (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) a
          (initialState submission .sign input))).exit = .success ∧
        Riscv.readBuffer (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) a
          (initialState submission .sign input))).state submission.layout.signature
            submission.sizes.signature = sig) ∧
    (evalWithAnswerFn hash (submission.run .sign input)).compressions =
      (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) a
        (initialState submission .sign input))).compressions := by
  have h := (evaluated_execute_complete (submission.image .sign) hash a
    (initialState submission .sign input) ha hc).2
  refine ⟨?_, (Submission.run_eq_short submission hash .sign input a ha hc).2⟩
  rw [Submission.run_sign_output_eq_some_iff]
  simp only [Submission.exec, h]

theorem Submission.verify_output_short (submission : Submission) (hash : Hash)
    (input : Input submission.sizes .verify) (a : Nat) (ha : a ≤ CYCLE_LIMIT)
    (hc : (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) a
      (initialState submission .verify input))).cycles < a) :
    (evalWithAnswerFn hash (submission.run .verify input)).output.isSome = true ↔
      (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) a
        (initialState submission .verify input))).exit = .success := by
  have h := (evaluated_execute_complete (submission.image .verify) hash a
    (initialState submission .verify input) ha hc).2
  rw [Submission.run_output_isSome_iff, h]

#print axioms Submission.verify_output_short
end ShrincsGolf
