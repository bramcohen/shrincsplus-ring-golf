import HT3LiveSavedRegs
import TopSeekCode
import HT3FirstEntry2752

/-! Statement and proofs; built by the lead before landing.

After a seek step that kept the scratch registers and a saved hash entry, the stack pointer, the mode
register and the persistent registers of the first entry equal those before the seek. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {v t u : MachineState}

theorem Saved.persistent_after_seek {a : BitVec 256} {l r : Word} {p : Nat}
    (kept : TopSeek.Kept v t) (saved : TopHash.Saved t u a l r p) :
    ∀ i ∈ Reg.x2 :: Reg.x7 :: HT3.FirstEntry.persistent, u.getReg i = v.getReg i := by
  intro i hi
  simp only [HT3.FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h <;> subst h <;>
    exact (saved.preserved_regs _ (by decide)).trans (kept.regs _ (by decide))

#print axioms Saved.persistent_after_seek
end Alias29.U2752.TopHash
