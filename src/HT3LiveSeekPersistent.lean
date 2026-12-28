import TopSeekCode
import HT3FirstEntry2752

/-! Statement and proofs; built by the lead before landing.

A kept seek state has every persistent register as before. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Kept.first_persistent {x y : MachineState} (kept : Kept x y) :
    ∀ i ∈ HT3.FirstEntry.persistent, y.getReg i = x.getReg i := by
  intro i hi
  simp only [HT3.FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact kept.regs _ (by decide)

#print axioms Kept.first_persistent
end Alias29.U2752.TopSeek
