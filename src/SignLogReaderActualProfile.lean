import SignOwnerOpening

/-! Statement and proofs; built by the lead before landing.

The profile word at 0x1900 survives the owner path and the final opening. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Lower (Pairs)
set_option autoImplicit false

theorem actual_profile {l : OwnerPath.Height} {r n : Nat} {p : Pairs} {s t u : MachineState}
    (out : OwnerPath.Output l r n p s t) (count : n + OwnerPath.height l = 36)
    (op : Reveal.Opening.PackedInput t u) : u.getMem 0x1900 = s.getMem 0x1900 := by
  have e1 : u.getMem 0x1900 = t.getMem 0x1900 :=
    op.frame 0x1900 (by decide) (by decide) (by decide)
  rw [e1]
  exact OwnerCodec.below out count 0x1900 (by decide) (by decide)

#print axioms actual_profile
end Alias29.U2752.SignerLog.Reader
