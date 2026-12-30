import ShrinkMetaRange2752
import Uniform2752FinalPProductEBankDefs

/-! Shrink2752.md, Contract metadata from one edge invariant. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank (sharedEBank)
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 100000

-- SharedEdgeSlices2752.md
set_option Elab.async false

private def edgeSlice (s : Fin 5) (r : Fin 3) : Prop :=
  ∀ (k : Fin 9) (m : Fin 5),
    ((sharedEBank.get (((s.val*3+r.val)*9+k.val)*5+m.val)).all fun e =>
      decide (e.a+e.b ≤ k.val+m.val) && e.shifts.all fun p => decide (p.1 < 20)) = true

private theorem edge_0_0 : edgeSlice 0 0 := by unfold edgeSlice; decide +kernel
private theorem edge_0_1 : edgeSlice 0 1 := by unfold edgeSlice; decide +kernel
private theorem edge_0_2 : edgeSlice 0 2 := by unfold edgeSlice; decide +kernel
private theorem edge_1_0 : edgeSlice 1 0 := by unfold edgeSlice; decide +kernel
private theorem edge_1_1 : edgeSlice 1 1 := by unfold edgeSlice; decide +kernel
private theorem edge_1_2 : edgeSlice 1 2 := by unfold edgeSlice; decide +kernel
private theorem edge_2_0 : edgeSlice 2 0 := by unfold edgeSlice; decide +kernel
private theorem edge_2_1 : edgeSlice 2 1 := by unfold edgeSlice; decide +kernel
private theorem edge_2_2 : edgeSlice 2 2 := by unfold edgeSlice; decide +kernel
private theorem edge_3_0 : edgeSlice 3 0 := by unfold edgeSlice; decide +kernel
private theorem edge_3_1 : edgeSlice 3 1 := by unfold edgeSlice; decide +kernel
private theorem edge_3_2 : edgeSlice 3 2 := by unfold edgeSlice; decide +kernel
private theorem edge_4_0 : edgeSlice 4 0 := by unfold edgeSlice; decide +kernel
private theorem edge_4_1 : edgeSlice 4 1 := by unfold edgeSlice; decide +kernel
private theorem edge_4_2 : edgeSlice 4 2 := by unfold edgeSlice; decide +kernel

theorem shared_edge_bounds : EdgeBounds sharedEBank := by
  change ∀ (s : Fin 5) (r : Fin 3), edgeSlice s r
  intro s r
  fin_cases s <;> fin_cases r
  · exact edge_0_0
  · exact edge_0_1
  · exact edge_0_2
  · exact edge_1_0
  · exact edge_1_1
  · exact edge_1_2
  · exact edge_2_0
  · exact edge_2_1
  · exact edge_2_2
  · exact edge_3_0
  · exact edge_3_1
  · exact edge_3_2
  · exact edge_4_0
  · exact edge_4_1
  · exact edge_4_2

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
