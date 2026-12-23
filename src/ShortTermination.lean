import EvaluatedCapFinish
import RunPreservesCost

/-! UNTESTED. `Submission.Termination` from a per-program, per-input fuel witness: some `a` with
`a ≤ CYCLE_LIMIT` whose bounded run has observed cycles strictly below `a`. `capfinish` makes the
bounded run equal to the full execution, and `run_cycles` reads the run's cycles from it.
`termination_of_short` takes keygen and sign witnesses and, for verify, only the 550601-step cycle
bound of `ShortVerification`, with no separate verify termination premise. -/

namespace ShrincsGolf
open OracleComp ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem Submission.termination_of_witness (submission : Submission)
    (h : ∀ (hash : Hash) (program : Program) (input : Input submission.sizes program),
      ∃ a, a ≤ CYCLE_LIMIT ∧
        (evalWithAnswerFn hash (Riscv.execute (submission.image program) a
          (initialState submission program input))).cycles < a) :
    submission.Termination := by
  intro hash program input
  obtain ⟨a, ha, hc⟩ := h hash program input
  rw [Submission.run_cycles,
    (evaluated_execute_complete (submission.image program) hash a
      (initialState submission program input) ha hc).2]
  exact lt_of_lt_of_le hc ha

theorem Submission.termination_of_short (submission : Submission)
    (hk : ∀ (hash : Hash) (input : Input submission.sizes .keygen), ∃ a, a ≤ CYCLE_LIMIT ∧
      (evalWithAnswerFn hash (Riscv.execute (submission.image .keygen) a
        (initialState submission .keygen input))).cycles < a)
    (hg : ∀ (hash : Hash) (input : Input submission.sizes .sign), ∃ a, a ≤ CYCLE_LIMIT ∧
      (evalWithAnswerFn hash (Riscv.execute (submission.image .sign) a
        (initialState submission .sign input))).cycles < a)
    (hv : ∀ (hash : Hash) (input : Input submission.sizes .verify),
      (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) 550601
        (initialState submission .verify input))).cycles ≤ 550600) :
    submission.Termination := by
  refine Submission.termination_of_witness submission ?_
  intro hash program input
  cases program with
  | keygen => exact hk hash input
  | sign => exact hg hash input
  | verify =>
      refine ⟨550601, by unfold CYCLE_LIMIT; norm_num, ?_⟩
      have := hv hash input
      omega

#print axioms Submission.termination_of_short
end ShrincsGolf
