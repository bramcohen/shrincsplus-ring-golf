import ExecSimCap
import RunOutputFailure

/-! UNTESTED. Run outputs from the `ExecSim` terminal relation. If the relation of a simulated
execution forces the exit to be `success`, the evaluated run has an output (for verify, the unit
output, so `some ()`); if it forces any other exit, the run has no output. Both go through
`ExecSim.eval` and `run_output_isSome_iff` / `run_output_eq_none_iff`. Any program is covered, and
verification is the case `program = .verify`. -/

namespace ShrincsGolf
open OracleComp ShrincsGolfCandidate.S2795.Machine.Base

theorem Submission.run_isSome_of_execSim (submission : Submission) (program : Program)
    (input : Input submission.sizes program) {β : Type} {R : Riscv.Execution → β → Nat → Nat → Prop}
    {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R (Riscv.execute (submission.image program) CYCLE_LIMIT
      (initialState submission program input)) ideal)
    (hR : ∀ e b blks calls, R e b blks calls → e.exit = .success) (hash : Hash) :
    (evalWithAnswerFn hash (submission.run program input)).output.isSome = true :=
  (Submission.run_output_isSome_iff submission hash program input).2
    (hR _ _ _ _ (hsim.eval hash))

theorem Submission.run_output_none_of_execSim (submission : Submission) (program : Program)
    (input : Input submission.sizes program) {β : Type} {R : Riscv.Execution → β → Nat → Nat → Prop}
    {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R (Riscv.execute (submission.image program) CYCLE_LIMIT
      (initialState submission program input)) ideal)
    (hR : ∀ e b blks calls, R e b blks calls → e.exit ≠ .success) (hash : Hash) :
    (evalWithAnswerFn hash (submission.run program input)).output = none :=
  (Submission.run_output_eq_none_iff submission hash program input).2
    (hR _ _ _ _ (hsim.eval hash))

#print axioms Submission.run_isSome_of_execSim
end ShrincsGolf
