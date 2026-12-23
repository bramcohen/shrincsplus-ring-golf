import ExecutionChargeBounds
import ExecutionChargeAlgebra

/-! UNTESTED. `Execution.charge` preserves the state as well as the exit (exit is
`Execution.charge_exit`), hence terminal status, and so a charged result is unfinished exactly
when the uncharged one is. Nested charges already simplify by `Execution.charge_charge`. -/

namespace ShrincsGolf
open ShrincsGolf.Riscv

theorem Execution.charge_state (r : Execution) (cycles blocks : Nat) :
    (r.charge cycles blocks).state = r.state := rfl

theorem Execution.charge_exit_ne_unfinished_iff (r : Execution) (cycles blocks : Nat) :
    (r.charge cycles blocks).exit ≠ .unfinished ↔ r.exit ≠ .unfinished := by
  rw [Execution.charge_exit]

#print axioms Execution.charge_exit_ne_unfinished_iff
end ShrincsGolf
