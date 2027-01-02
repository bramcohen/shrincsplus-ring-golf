import TopCombineShared
import OwnerMatchedCode2752

/-! Instantiate both the row walk and lookup block at each of the
six callback sites. All positions are counted from seek. -/
namespace Alias29.U2752.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {r : Nat}

theorem flow (h : Site b r) : TopCombine.Flow Signer.image (loc b r) true := by
  cases h with
  | owner h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  | lower h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem at_compare :
    TopCombine.addrAt true (loc b r) 324 = loc b (r+85) := shift 85

theorem at_filter :
    TopCombine.addrAt true (loc b r) 351 = loc b (r+127) := shift 127

theorem at_matched :
    TopCombine.addrAt true (loc b r) 240 = loc b r := BitVec.add_zero _

end Alias29.U2752.OwnerLoop
