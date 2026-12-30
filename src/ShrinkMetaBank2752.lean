import ShrinkMetaRange2752
import Uniform2752FinalPProductEBankDefs

/-! Shrink2752.md, Contract metadata from one edge invariant. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank (sharedEBank)
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 100000

theorem shared_edge_bounds : EdgeBounds sharedEBank := by
  unfold EdgeBounds
  decide +kernel

theorem shared_metadata (q u j : Nat) (S : NatBank) (lo hi : Nat) (hj : j ≤ 10) :
    checkRange lo hi (checkContractMeta q u (min q 9) j S sharedEBank) = true :=
  meta_range q u j S sharedEBank lo hi hj shared_edge_bounds

theorem shared_metadata9 (q u j : Nat) (S : NatBank) (hq : 9 ≤ q) (hj : j ≤ 10) :
    checkRange 0 6006 (checkContractMeta q u 9 j S sharedEBank) = true := by
  have h := shared_metadata q u j S 0 6006 hj
  rw [min_eq_right hq] at h
  exact h

#print axioms shared_edge_bounds
#print axioms shared_metadata
#print axioms shared_metadata9
end Uniform2754.ChainDetailed.Product.CellCommon
