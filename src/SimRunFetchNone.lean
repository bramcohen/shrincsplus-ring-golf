import SimRunTerminal

/-! UNTESTED. `SimRun.terminal` specialized to a missing instruction after the charged prefix:
the run ends in a failure at the state reached, with the prefix cycles and blocks unchanged (a
missing fetch charges nothing). -/

namespace ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem SimRun.fetch_none {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m fuel : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : SimRun image s ideal m P) (hfuel : m + 1 ≤ fuel)
    (hfault : ∀ t a c, P t a c → c.steps ≤ m →
      fetch image t = none ∧
      R { exit := .failure, state := t, cycles := c.cycles, compressions := c.blocks }
        a c.blocks c.calls) :
    ExecSim R (Riscv.execute image fuel s) ideal := by
  refine SimRun.terminal hrun hfuel ?_
  intro t a c hp hs
  obtain ⟨hf, hr⟩ := hfault t a c hp hs
  refine ⟨{ exit := .failure, state := t, cycles := 0, compressions := 0 },
    fun n => by simp [Riscv.execute, hf], ?_⟩
  simpa [Execution.charge] using hr

#print axioms SimRun.fetch_none
end ShrincsGolfCandidate.S2795.Machine.Base
