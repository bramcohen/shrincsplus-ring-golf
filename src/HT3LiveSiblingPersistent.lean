import HT3LaunchSibling2752
import HT3FirstEntry2752

/-! Statement and proofs; built by the lead before landing.

A sibling pair state keeps every persistent register of the first entry as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.persistent_regs {m : Mode} {x w : MachineState} {par l r : Word}
    (b : SiblingPair m x w par l r) : ∀ i ∈ FirstEntry.persistent, w.getReg i = x.getReg i := by
  intro i hi
  simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact b.regs _ (by decide)

#print axioms SiblingPair.persistent_regs
end Alias29.U2752.HT3.Launch
