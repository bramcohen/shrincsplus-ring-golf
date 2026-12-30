import Uniform2752FinalPProductCellCompact

/-! Shrink2752.md, Sparse contract trie. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Sparse
set_option autoImplicit false
set_option maxHeartbeats 1800000

def stops (n w : Nat) := ((List.range (n/w)).map (fun i => (i+1)*w)) ++ [n]

theorem sorted_end (n w : Nat) : (stops n w).getLastD 0 = n := by
  simp [stops]
#print axioms sorted_end

theorem by_slices (n w : Nat) {p : Nat → Bool} (hs : cutsSorted 0 (stops n w) = true)
    (h : CutsOK p 0 (stops n w)) : checkRange 0 n p = true := by
  have e := checkRange_of_cuts (stops n w) 0 hs h
  rw [sorted_end] at e
  exact e

#print axioms by_slices
end Uniform2754.ChainDetailed.Product.CellCommon.Sparse
