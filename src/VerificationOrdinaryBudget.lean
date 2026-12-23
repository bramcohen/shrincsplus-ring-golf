import VerificationResidual

/-! UNTESTED. The numeric side of the residual split at 2753 bytes. With the oracle price 130 per
block and the cycle cap 550600, after `b ≤ 2258` charged blocks the ordinary cycles allowed are
`550600 - 130 * b`, at least 257060, and the subtraction loses nothing. For a result whose blocks
fit the cap, `residual + 130 * compressions ≤ 550600` is exactly `residual ≤ 550600 - 130 *
compressions`. -/

namespace ShrincsGolf
open OracleComp

theorem ordinary_budget_bounds (b : Nat) (hb : b ≤ 2258) :
    257060 ≤ 550600 - ORACLE_QUERY_RISCV_CYCLES * b ∧
      ORACLE_QUERY_RISCV_CYCLES * b + (550600 - ORACLE_QUERY_RISCV_CYCLES * b) = 550600 := by
  unfold ORACLE_QUERY_RISCV_CYCLES
  omega

theorem Riscv.Execution.residual_le_iff (r : Riscv.Execution) (hb : r.compressions ≤ 2258) :
    r.residual + ORACLE_QUERY_RISCV_CYCLES * r.compressions ≤ 550600 ↔
      r.residual ≤ 550600 - ORACLE_QUERY_RISCV_CYCLES * r.compressions := by
  unfold ORACLE_QUERY_RISCV_CYCLES
  omega

#print axioms ordinary_budget_bounds
end ShrincsGolf
