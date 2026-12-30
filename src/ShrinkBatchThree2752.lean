import ShrinkBatch2752
import ShrinkScalarLeaf2752

/-! Shrink2752.md, Sparse contract trie. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Sparse
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Uniform2754.ChainDetailed.Product.SharedEBank (sharedEBank)
namespace Batch
variable (a : Batch)

def candidate3 :=
  populate (mark a.q a.u 9 3 a.rad a.quota stateByRank9) (a.value 3) 15 0 1

def fast3 :=
  Convolution.scalarLeaf a.q a.u 9 a.mask stateByRank9 sharedEBank (a.bank 4)

def test3 (t : PairBank) (i : Nat) := audit a.fast3 7 i 256 (t.nav 8 i)

theorem finish3 (t : PairBank) (hq : 9 ≤ a.q) (h4 : a.Valid 4)
    (hc : t.canonTop 8 = true) (ht : checkRange 0 256 (a.test3 t) = true)
    (hr : checkRange 0 2002 (a.row 3 t) = true) : a.Valid 3 := by
  have hm := shared_metadata9 a.q a.u 3 stateByRank9 hq (by decide)
  have he : a.fast3 = a.value 3 :=
    Convolution.scalarLeaf_eq (q := a.q) (u := a.u) (capN := 9) (next := a.bank 4)
      a.mask (min_eq_right hq).symm checkRankInv9_ok h4.1 hm
  have ha : audit (a.value 3) 15 0 1 t = true := by
    rw [← he]
    refine audit_join a.fast3 7 8 t 0 1 hc fun i hi => ?_
    rw [Nat.one_mul, Nat.zero_add, Nat.one_mul]
    exact checkRange_zero ht hi
  obtain ⟨hw,hf⟩ := split_joint a.q a.u 9 a.mask a.rad a.quota stateByRank9 3 t (a.bank 3) 2002 hr
  exact ⟨hw, sparse_range a.q a.u 9 a.mask a.rad a.quota stateByRank9 sharedEBank 3 t
    (a.bank 3) (a.bank 4) checkRankInv9_ok ha hm hf⟩

#print axioms finish3
end Batch
end Uniform2754.ChainDetailed.Product.CellCommon.Sparse
