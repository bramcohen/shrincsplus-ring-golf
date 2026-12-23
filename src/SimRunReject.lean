import SimRunTerminal

/-! UNTESTED. `SimRun.terminal` specialized to the rejecting terminals after the charged prefix:
an ordinary step that does not run (`ordinaryStep = none`, ECALL excluded), an ECALL whose `x5` is
neither 0 nor 1, and an ECALL with `x5 = 0` whose hash arguments are rejected. Each ends in a failure
at the state reached with exactly one more cycle and no extra blocks. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem execute_pure_ordinary_none {image : Image} {s : MachineState} {i : Instruction}
    (n : Nat) (hf : fetch image s = some i) (hne : i ≠ .base .ECALL)
    (hs : ordinaryStep s i = none) :
    Riscv.execute image (n + 1) s =
      pure { exit := .failure, state := s, cycles := 1, compressions := 0 } := by
  cases i with
  | base j =>
      cases j <;> first | exact absurd rfl hne | simp_all [Riscv.execute]
  | word op rd rs1 rs2 => simp [Riscv.execute, hf, hs]
  | sraiw rd rs sh => simp [Riscv.execute, hf, hs]

theorem SimRun.ordinary_none {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m fuel : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : SimRun image s ideal m P) (hfuel : m + 1 ≤ fuel)
    (hfault : ∀ t a c, P t a c → c.steps ≤ m → ∃ i,
      fetch image t = some i ∧ i ≠ .base .ECALL ∧ ordinaryStep t i = none ∧
      R { exit := .failure, state := t, cycles := c.cycles + 1, compressions := c.blocks }
        a c.blocks c.calls) :
    ExecSim R (Riscv.execute image fuel s) ideal := by
  refine SimRun.terminal hrun hfuel ?_
  intro t a c hp hs
  obtain ⟨i, hf, hne, hn, hr⟩ := hfault t a c hp hs
  refine ⟨{ exit := .failure, state := t, cycles := 1, compressions := 0 },
    fun n => execute_pure_ordinary_none n hf hne hn, ?_⟩
  simpa [Execution.charge, Nat.add_comm] using hr

theorem SimRun.ecall_unsupported {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m fuel : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : SimRun image s ideal m P) (hfuel : m + 1 ≤ fuel)
    (hfault : ∀ t a c, P t a c → c.steps ≤ m →
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 ≠ 0#64 ∧ t.getReg .x5 ≠ 1#64 ∧
      R { exit := .failure, state := t, cycles := c.cycles + 1, compressions := c.blocks }
        a c.blocks c.calls) :
    ExecSim R (Riscv.execute image fuel s) ideal := by
  refine SimRun.terminal hrun hfuel ?_
  intro t a c hp hs
  obtain ⟨hf, h0, h1, hr⟩ := hfault t a c hp hs
  refine ⟨{ exit := .failure, state := t, cycles := 1, compressions := 0 },
    fun n => by simp [Riscv.execute, hf, h0, h1], ?_⟩
  simpa [Execution.charge, Nat.add_comm] using hr

theorem SimRun.ecall_rejected {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m fuel : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : SimRun image s ideal m P) (hfuel : m + 1 ≤ fuel)
    (hfault : ∀ t a c, P t a c → c.steps ≤ m →
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 0#64 ∧
      hashArgumentsValid t = false ∧
      R { exit := .failure, state := t, cycles := c.cycles + 1, compressions := c.blocks }
        a c.blocks c.calls) :
    ExecSim R (Riscv.execute image fuel s) ideal := by
  refine SimRun.terminal hrun hfuel ?_
  intro t a c hp hs
  obtain ⟨hf, h0, hv, hr⟩ := hfault t a c hp hs
  have h1 : t.getReg .x5 ≠ 1#64 := by rw [h0]; decide
  refine ⟨{ exit := .failure, state := t, cycles := 1, compressions := 0 },
    fun n => by simp [Riscv.execute, hf, h0, hv, h1], ?_⟩
  simpa [Execution.charge, Nat.add_comm] using hr

#print axioms SimRun.ecall_rejected
end ShrincsGolfCandidate.S2795.Machine.Base
