import ShrincsGolf.Riscv

/-! UNTESTED. Algebra of `Execution.charge` for composing segments: charging twice adds the
charges, charging nothing is the identity, and the exit and final state are never touched. -/

namespace ShrincsGolf.Riscv

theorem Execution.charge_zero (r : Execution) : r.charge 0 0 = r := by
  cases r
  simp [Execution.charge]

theorem Execution.charge_charge (r : Execution) (c₁ b₁ c₂ b₂ : Nat) :
    (r.charge c₁ b₁).charge c₂ b₂ = r.charge (c₂ + c₁) (b₂ + b₁) := by
  cases r
  simp [Execution.charge, Nat.add_assoc]

theorem Execution.charge_cycles (r : Execution) (c b : Nat) :
    (r.charge c b).cycles = c + r.cycles := rfl

theorem Execution.charge_compressions (r : Execution) (c b : Nat) :
    (r.charge c b).compressions = b + r.compressions := rfl

theorem Execution.charge_state (r : Execution) (c b : Nat) :
    (r.charge c b).state = r.state := rfl

#print axioms Execution.charge_charge
end ShrincsGolf.Riscv
