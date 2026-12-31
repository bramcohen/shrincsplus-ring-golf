import TreeLeafSetup2752
import SignLogTransport2752

/-! Statement and proofs; built by the lead before landing.

The tree-leaf window at 0x5e04 is unchanged in the failure-log signer image. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)
set_option autoImplicit false

theorem tree_leaf_code : CodeAt image 24068 TreeLeaf.code :=
  codeAt TreeLeaf.signer_at (by decide +kernel)

#print axioms tree_leaf_code
end Alias29.U2752.SignerLog
