import SignLogTreeClear

/-! Statement and proofs; built by the lead before landing.

Across the tree range 0x5808 to 0x71a0 the failure-log signer image fetches the same instruction as the installed signer. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem tree_fetch (s : MachineState) (lo : 0x5808 ≤ s.pc.toNat) (hi : s.pc.toNat < 0x71a0) :
    fetch image s = fetch Signer.image s :=
  fetch_eq s (fun _ => clear_tree lo hi)

#print axioms tree_fetch
end Alias29.U2752.SignerLog
