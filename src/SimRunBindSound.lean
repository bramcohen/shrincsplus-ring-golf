import ExecCostSound

/-! UNTESTED. `SimRun.bind` lifted with the cost invariant: if the first part and each second part
carry `ExecCost.Sound` (steps at most cycles, blocks charged), the bound run's terminal relation is
the original one together with `c.Sound`, using `ExecCost.sound_add` on `c = c₁.add c₂`. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem SimRun.bind_sound {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (P₂ t a c₁))
    (s₁ : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → c.Sound)
    (s₂ : ∀ t a c₁ u b c₂, P₂ t a c₁ u b c₂ → c₂.steps ≤ m₂ → c₂.Sound) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => (∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) ∧ c.Sound) := by
  refine (SimRun.bind h₁ h₂).conseq le_rfl ?_
  rintro u b c ⟨t, a, c₁, c₂, h1, h2, h3, h4, h5⟩ _
  refine ⟨⟨t, a, c₁, c₂, h1, h2, h3, h4, h5⟩, ?_⟩
  rw [h5]
  exact ExecCost.sound_add (s₁ t a c₁ h1 h2) (s₂ t a c₁ u b c₂ h3 h4)

#print axioms SimRun.bind_sound
end ShrincsGolfCandidate.S2795.Machine.Base
