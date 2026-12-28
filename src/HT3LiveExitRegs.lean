import TopTwins
import HT3FirstEntry2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan loop exits, the stack pointer and the seven persistent registers of the first entry
are unchanged. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState} {n : Nat} {base : Word}

theorem Exit.live_regs (out : Exit s t n base) :
    ∀ i ∈ Reg.x2 :: HT3.FirstEntry.persistent, t.getReg i = s.getReg i := by
  intro i hi
  simp only [HT3.FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact out.regs _ (by decide)

#print axioms Exit.live_regs
end Alias29.U2752.TopTwins
