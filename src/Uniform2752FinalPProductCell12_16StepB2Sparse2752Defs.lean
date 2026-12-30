import Uniform2752FinalPProductCell12_16Defs
import ShrinkTriePopulate2752

/-! Shrink2752.md, Sparse contract trie. -/
namespace Uniform2754.ChainDetailed.Product.Cell12_16.SparseProbe
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.CellCommon.Sparse
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

abbrev slotLeaf := contractLeaf 12 16 9 15 3 stateBankCell sharedEBank panelOnes panelMask bank4_12_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def slotBank : PairBank :=
  eval% populate (mark 12 16 9 3 rad12_16 quota12_16 stateBankCell) slotLeaf 15 0 1

def valid (i : Nat) := audit slotLeaf 7 i 256 (slotBank.nav 8 i)

theorem top : slotBank.canonTop 8 = true := by decide +kernel

#print axioms top
end Uniform2754.ChainDetailed.Product.Cell12_16.SparseProbe
