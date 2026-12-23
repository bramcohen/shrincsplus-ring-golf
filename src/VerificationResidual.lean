import ExecuteHashCycles
import VerificationExecCeilings

/-! UNTESTED. The verification cycle condition split into the ordinary-cycle residual plus
`ORACLE_QUERY_RISCV_CYCLES` per block. By `execute_hashCharged` the natural subtraction defining
the residual loses nothing, so the split condition is equivalent to the plain cycle bound. -/

namespace ShrincsGolf
open OracleComp

/-- Cycles left after charging every compression at the oracle price: the ordinary instructions. -/
def Riscv.Execution.residual (r : Riscv.Execution) : Nat :=
  r.cycles - ORACLE_QUERY_RISCV_CYCLES * r.compressions

theorem Riscv.Execution.residual_add {r : Riscv.Execution} (h : Riscv.HashCharged r) :
    r.residual + ORACLE_QUERY_RISCV_CYCLES * r.compressions = r.cycles :=
  Nat.sub_add_cancel h

theorem Submission.verificationCycles_iff_residual (submission : Submission) (C : Nat) :
    submission.VerificationCycles C ↔
      ∀ (hash : Hash) (input : Input submission.sizes .verify),
        (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) CYCLE_LIMIT
            (initialState submission .verify input))).residual +
          ORACLE_QUERY_RISCV_CYCLES *
            (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) CYCLE_LIMIT
              (initialState submission .verify input))).compressions ≤ C := by
  rw [Submission.verificationCycles_iff_execute]
  constructor
  · intro h hash input
    rw [Riscv.Execution.residual_add (Riscv.execute_hashCharged _ hash _ _)]
    exact h hash input
  · intro h hash input
    have := h hash input
    rwa [Riscv.Execution.residual_add (Riscv.execute_hashCharged _ hash _ _)] at this

#print axioms Submission.verificationCycles_iff_residual
end ShrincsGolf
