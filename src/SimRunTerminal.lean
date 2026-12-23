import Alias29Sim

/-! UNTESTED. `SimRun0.halt` generalized to any terminal continuation: at the state `t` reached
after the charged prefix `c`, every positive residual fuel evaluates to one known pure result `r`.
The prefix costs are preserved (`r.charge c.cycles c.blocks`). Fetch failure, rejected ECALL,
a step that does not run and the halting ECALL are all instances. Mirrors the `halt` proof. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem SimRun0.terminal {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m fuel : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : SimRun0 image s ideal m P) (hfuel : m + 1 ≤ fuel)
    (hterm : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ r : Execution, (∀ n, Riscv.execute image (n + 1) t = pure r) ∧
        R (r.charge c.cycles c.blocks) a c.blocks c.calls) :
    ExecSim R (Riscv.execute image fuel s) ideal := by
  have hb : ideal >>= pure = ideal := bind_pure ideal
  rw [← hb]
  apply hrun fuel (by omega) pure R
  intro t a c hp hst
  obtain ⟨r, hr, hR⟩ := hterm t a c hp hst
  have hfk : (fuel - c.steps - 1) + 1 = fuel - c.steps := by omega
  rw [← hfk, hr]
  apply ExecSim.pure
  simpa [Nat.add_zero] using hR

theorem SimRun.terminal {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m fuel : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : SimRun image s ideal m P) (hfuel : m + 1 ≤ fuel)
    (hterm : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ r : Execution, (∀ n, Riscv.execute image (n + 1) t = pure r) ∧
        R (r.charge c.cycles c.blocks) a c.blocks c.calls) :
    ExecSim R (Riscv.execute image fuel s) ideal :=
  SimRun0.terminal hrun hfuel fun t a c hp hs => hterm t a c hp.1 hs

#print axioms SimRun.terminal
end ShrincsGolfCandidate.S2795.Machine.Base
