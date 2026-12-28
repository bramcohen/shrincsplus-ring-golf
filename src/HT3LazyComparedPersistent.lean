import HT3LaunchGroupCompare2752

/-! Statement and proofs; built by the lead before landing.

A comparison of one pending left label with a completed right record preserves the stack pointer
and the seven persistent registers of the first entry. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {v z : MachineState} {j : Nat} {l r : Word}

theorem Compared.persistent_regs (c : Compared m v z j l r) :
    ∀ i ∈ Reg.x2 :: FirstEntry.persistent, z.getReg i = v.getReg i := by
  intro i hi
  simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact c.regs _ (by decide)

#print axioms Compared.persistent_regs
end Alias29.U2752.HT3.Launch.Group
