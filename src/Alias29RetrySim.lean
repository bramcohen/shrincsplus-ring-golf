import Alias29RetryCount
namespace ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem SimRun.splice {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m M : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m P) (hm : m ≤ M)
    (h₂ : ∀ t a c, P t a c → c.steps ≤ m →
      SimRun image t (ideal₂ a) (M-c.steps) (fun u b d => Q u b (c.add d))) :
    SimRun image s (ideal₁ >>= ideal₂) M Q := by
  intro fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h₁ fuel (by omega) (fun a => ideal₂ a >>= cont) R
  intro t a c hp hs
  apply h₂ t a c hp.1 hs (fuel-c.steps) (by omega) cont
    (fun e b tailBlks tailCalls =>
      R (e.charge c.cycles c.blocks) b (c.blocks + tailBlks) (c.calls + tailCalls))
  intro u b d hd hd'
  have hc := hcont u b (c.add d) ⟨hd.1,hp.2.bind hd.2⟩ (by simp [ExecCost.add];omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e g tailBlks tailCalls hr
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr
#print axioms SimRun.splice
end ShrincsGolfCandidate.S2795.Machine.Base
