import Uniform2752FinalPProductCellCompact

namespace Uniform2754.ChainDetailed.Product

theorem scalarAllOfRange {p : ℕ → Bool} {n : ℕ}
    (h : CellCommon.checkRange 0 n p = true) : (List.range n).all p = true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact CellCommon.checkRange_zero h (List.mem_range.mp hr)

#print axioms scalarAllOfRange
end Uniform2754.ChainDetailed.Product
