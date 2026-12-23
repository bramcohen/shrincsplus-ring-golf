import ExecCostSound

/-! UNTESTED. `SimRun.then_steps_var` preserving the cost invariant: if the prefix postcondition
gives a sound cost and each variable ordinary tail is a `Steps` run, the combined postcondition
keeps `c.Sound` on the extended cost `c.add ⟨k, cyc, 0, 0⟩`, using `Steps.le_cycles`. Not a
one-line consequence of the existing lemma, which has no soundness conjunct. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem SimRun.then_steps_var_sound {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : SimRun image s ideal m P)
    (hP : ∀ t a c, P t a c → c.steps ≤ m → c.Sound)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧
        ShrincsGolfCandidate.M167_2832.Machine.Rv.Steps image t k cyc u ∧
        Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    SimRun image s ideal (m + M) (fun u a c => Q u a c ∧ c.Sound) := by
  refine SimRun.then_steps_var hr ?_
  intro t a c hp h
  obtain ⟨k, cyc, u, hk, hst, hq⟩ := hs t a c hp h
  exact ⟨k, cyc, u, hk, hst, hq, ExecCost.sound_add (hP t a c hp h)
    (ExecCost.sound_of_steps hst)⟩

#print axioms SimRun.then_steps_var_sound
end ShrincsGolfCandidate.S2795.Machine.Base
