import HT3LaunchOffer2752
import HT3LiveSeekNonce

/-! Statement and proofs; built by the lead before landing.

After a seek step that keeps the memory and the frame register, the nonce of the tip of an append is the
word of the older list length. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
open LeafMark (Mode)

theorem AppendTip.seek_nonce {m : Mode} {u t : MachineState} {j n : Nat} {a d : Word}
    (b : AppendTip m u j a d n) (k : TopSeek.Kept u t) (pos : t.getReg .x4 = u.getReg .x4) :
    TopHash.nonce t = Frames.w n :=
  (k.tip_nonce_eq pos).trans b.nonce

#print axioms AppendTip.seek_nonce
end Alias29.U2752.HT3.Launch.Group
