import HT3LiveSavedRegs
import TopSeekCode
import HT3FirstEntry2752
import HT3FrameInstall2752

/-! Statement and proofs; built by the lead before landing.

After the seek step and the saved hash entry of an append tip, the stack register and every persistent
register of the first entry are as they were before the seek. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem append_persistent_regs {u t v : MachineState} {a : BitVec 256} {n : Nat}
    (k : TopSeek.Kept u t) (saved : TopHash.Saved t v a (Frames.w n) 0 1) :
    ∀ i ∈ Reg.x2 :: FirstEntry.persistent, v.getReg i = u.getReg i := by
  intro i hi
  unfold FirstEntry.persistent at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (saved.preserved_regs _ (by decide)).trans (k.regs _ (by decide))

#print axioms append_persistent_regs
end Alias29.U2752.HT3.Launch.Group
