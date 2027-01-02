import ProductCuts2752
import Uniform2752FinalPProductFullLowBuild

namespace Uniform2754.ChainDetailed.Product

theorem blkCuts5 {fl : Uniform2754.Small.Packed.Low} {q u b : ℕ} {curT nextT : ℕ → ℕ}
    (c1 c2 c3 c4 : ℕ)
    (hc : CellCommon.cutsSorted 0 [c1, c2, c3, c4, q + 1] = true := by decide)
    (h0 : CellCommon.checkRange 0 c1 (checkRowStep fl u b q curT nextT) = true := by decide +kernel)
    (h1 : CellCommon.checkRange c1 c2 (checkRowStep fl u b q curT nextT) = true := by decide +kernel)
    (h2 : CellCommon.checkRange c2 c3 (checkRowStep fl u b q curT nextT) = true := by decide +kernel)
    (h3 : CellCommon.checkRange c3 c4 (checkRowStep fl u b q curT nextT) = true := by decide +kernel)
    (h4 : CellCommon.checkRange c4 (q + 1) (checkRowStep fl u b q curT nextT) = true := by decide +kernel) :
    checkBlockStep fl q u b curT nextT = true :=
  scalarAllOfRange (p := checkRowStep fl u b q curT nextT) (n := q + 1)
    (CellCommon.checkRange_of_cuts (p := checkRowStep fl u b q curT nextT) [c1, c2, c3, c4, q + 1] 0 hc
      ⟨h0, h1, h2, h3, h4, trivial⟩)

end Uniform2754.ChainDetailed.Product
