import ExecutionChargeBounds
import ExecutionChargeAlgebra

/-! UNTESTED. `Execution.charge` preserves the exit (`Execution.charge_exit`) and the state
(`Execution.charge_state`, already in `ExecutionChargeAlgebra`), hence terminal status, and so a charged result is unfinished exactly
when the uncharged one is. Nested charges already simplify by `Execution.charge_charge`. -/

namespace ShrincsGolf.Riscv

theorem Execution.charge_exit_ne_unfinished_iff (r : Execution) (cycles blocks : Nat) :
    (r.charge cycles blocks).exit ≠ .unfinished ↔ r.exit ≠ .unfinished := by
  rw [Execution.charge_exit]

#print axioms Execution.charge_exit_ne_unfinished_iff
end ShrincsGolf.Riscv
