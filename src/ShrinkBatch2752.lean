import ShrinkStops2752
import ShrinkTrieJoin2752
import ShrinkTriePopulate2752
import ShrinkJoint2752
import ShrinkMetaBank2752

/-! Shrink2752.md, Sparse contract trie. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Sparse
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Uniform2754.ChainDetailed.Product.SharedEBank (sharedEBank)

structure Batch where
  q : Nat
  u : Nat
  mask : Nat
  rad : Nat → Nat → Nat → Nat
  quota : Nat → List (Nat × Nat × Nat)
  bank : Nat → PairBank

namespace Batch
variable (a : Batch) (j : Nat)

def value :=
  contractLeaf a.q a.u 9 a.mask j stateByRank9 sharedEBank panelOnes panelMask (a.bank (j+1))

def candidate :=
  populate (mark a.q a.u 9 j a.rad a.quota stateByRank9) (a.value j) 13 0 1

def test (t : PairBank) (i : Nat) := audit (a.value j) 7 i 64 (t.nav 6 i)

def row (t : PairBank) :=
  joint a.q a.u 9 a.mask a.rad a.quota stateByRank9 j t (a.bank j)

def Valid : Prop :=
  checkRange 0 2002 (checkWellFormedAt a.q stateByRank9 j (a.bank j)) = true ∧
  checkRange 0 2002 (checkStepAt a.q a.u 9 a.rad a.quota stateByRank9 sharedEBank
    panelOnes panelMask j (a.bank j) (a.bank (j+1))) = true

theorem finish (t : PairBank) (hq : 9 ≤ a.q) (hj : j ≤ 10) (hne : j ≠ 3)
    (hc : t.canonTop 6 = true) (ht : checkRange 0 64 (a.test j t) = true)
    (hr : checkRange 0 2002 (a.row j t) = true) : a.Valid j := by
  have ha : audit (a.value j) (contractDepth 9 j) 0 1 t = true := by
    rw [contractDepth, if_neg hne]
    refine audit_join (a.value j) 7 6 t 0 1 hc fun i hi => ?_
    rw [Nat.one_mul, Nat.zero_add, Nat.one_mul]
    exact checkRange_zero ht hi
  obtain ⟨hw,hf⟩ := split_joint a.q a.u 9 a.mask a.rad a.quota stateByRank9 j t (a.bank j) 2002 hr
  exact ⟨hw, sparse_range a.q a.u 9 a.mask a.rad a.quota stateByRank9 sharedEBank j t
    (a.bank j) (a.bank (j+1)) checkRankInv9_ok ha
    (shared_metadata9 a.q a.u j stateByRank9 hq hj) hf⟩

#print axioms finish
end Batch
end Uniform2754.ChainDetailed.Product.CellCommon.Sparse
