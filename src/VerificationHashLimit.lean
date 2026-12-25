import Verification2752
import EvaluatedExecuteMono

/-! An exact way to refute an overly small verification allowance. It suffices
to exhibit the prefix just before the first HASH that exceeds the limit.
The rest of the execution, including its exit status, is immaterial. -/

namespace ShrincsGolf.Riscv
open OracleComp OracleSpec RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- Only a valid HASH adds blocks. A malformed HASH request adds none. -/
def nextBlocks (image : Image) (s : MachineState) : Nat :=
  match fetch image s with
  | some (.base .ECALL) =>
    if s.getReg .x5 = 0 && hashArgumentsValid s then (hashInput s).blocks else 0
  | _ => 0

theorem one_step_blocks (image : Image) (h : Hash) (s : MachineState) :
    (evalWithAnswerFn h (execute image 1 s)).compressions = nextBlocks image s := by
  simp only [execute, nextBlocks]
  repeat' split
  all_goals simp [Execution.charge] <;> grind only

theorem next_blocks (image : Image) (h : Hash) (s : MachineState) (n : Nat)
    (live : (evalWithAnswerFn h (execute image n s)).exit = .unfinished) :
    let r := evalWithAnswerFn h (execute image n s)
    (evalWithAnswerFn h (execute image (n + 1) s)).compressions =
      r.compressions + nextBlocks image r.state := by
  rw [evaluated_execute_split]
  simp only [resume, live, if_true, Execution.charge, one_step_blocks]

/-- Necessary and sufficient, including multi-block calls that jump over the
threshold. No lower bound on the length of an accepting path is needed. -/
theorem exceeds_iff (image : Image) (h : Hash) (s : MachineState) (fuel cap : Nat) :
    cap < (evalWithAnswerFn h (execute image fuel s)).compressions ↔
      ∃ n < fuel, let r := evalWithAnswerFn h (execute image n s)
        r.exit = .unfinished ∧ r.compressions ≤ cap ∧
        cap < r.compressions + nextBlocks image r.state := by
  constructor
  · induction fuel with
    | zero => simp [execute]
    | succ k ih =>
      intro over
      by_cases old : cap < (evalWithAnswerFn h (execute image k s)).compressions
      · obtain ⟨n, hn, witness⟩ := ih old
        exact ⟨n, by omega, witness⟩
      have live : (evalWithAnswerFn h (execute image k s)).exit = .unfinished := by
        by_contra done
        rw [evaluated_execute_stable image h k s 1 done] at over
        exact old over
      rw [next_blocks image h s k live] at over
      exact ⟨k, Nat.lt_succ_self k, live, Nat.le_of_not_lt old, over⟩
  · rintro ⟨n, hn, live, _, over⟩
    have mono := (evaluated_execute_mono image h (n+1) s (fuel-(n+1))).2
    rw [Nat.add_sub_of_le hn, next_blocks image h s n live] at mono
    exact lt_of_lt_of_le over mono

#print axioms one_step_blocks
#print axioms next_blocks
#print axioms exceeds_iff
end ShrincsGolf.Riscv

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp

theorem fails_iff_crossing (s : Submission) (hs : s.sizes = size) :
    ¬s.VerificationCompressionLimit ↔
      ∃ (h : Hash) (input : Input s.sizes .verify) (n : Nat), n < CYCLE_LIMIT ∧
        let r := evalWithAnswerFn h (execute (s.image .verify) n (initialState s .verify input))
        r.exit = .unfinished ∧ r.compressions ≤ 2257 ∧
          2257 < r.compressions + nextBlocks (s.image .verify) r.state := by
  unfold Submission.VerificationCompressionLimit
  simp only [s.run_compressions, congrArg Sizes.signature hs, compression_limit_iff,
    not_forall, Nat.not_le, exceeds_iff]

#print axioms fails_iff_crossing
end Alias29.U2752
