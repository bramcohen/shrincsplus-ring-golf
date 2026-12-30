import SignLogCapSeekPartner2752
import SignLogCapReload2752

/-! Each owner seek window of the capped signer holds the owner partner loop at offset 39. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

theorem scanWindow (t : Tree) : ScanWindow SignerLog.image (Site.owner t).seek := by
  cases t <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

#print axioms scanWindow
end Alias29.U2752.LogHeads.Bucket.Site.S11
