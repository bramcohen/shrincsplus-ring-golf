import ShrincsGolf.Riscv
namespace ShrincsGolf.Riscv
theorem Execution.charge_zero (r : Execution) : r.charge 0 0 = r := by
 cases r
 simp [Execution.charge]
theorem Execution.charge_charge (r : Execution) (c₁ b₁ c₂ b₂ : Nat) :
  (r.charge c₁ b₁).charge c₂ b₂ = r.charge (c₂ + c₁) (b₂ + b₁) := by
 cases r
 simp [Execution.charge, Nat.add_assoc]
#print axioms Execution.charge_charge
end ShrincsGolf.Riscv
