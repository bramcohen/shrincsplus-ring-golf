import HT3LaunchOffer2752
import HT3LiveSavedKeep

/-! Statement and proofs; built by the lead before landing.

After a saved hash entry that follows a seek step of an append tip, every word outside the packet area and
outside the 32-byte record at the destination is as it was before the seek. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open LeafMark (Mode)
set_option autoImplicit false

theorem AppendTip.saved_keep {m : Mode} {u t v : MachineState} {j n : Nat} {a d : Word}
    {ans : BitVec 256} (b : AppendTip m u j a d n) (k : TopSeek.Kept u t)
    (slot : TopHash.slot t = TopHash.slot u)
    (saved : TopHash.Saved t v ans (Frames.w n) 0 1) :
    ∀ q : Word, (q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat) →
      (q.toNat < d.toNat ∨ d.toNat + 32 ≤ q.toNat) → v.getMem q = u.getMem q := by
  intro q away far
  exact (saved.keep_outside q away (by rw [slot,b.dest]; exact far)).trans (congrFun k.mem q)

#print axioms AppendTip.saved_keep
end Alias29.U2752.HT3.Launch.Group
