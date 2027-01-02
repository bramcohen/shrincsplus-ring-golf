import Uniform2752FinalPProductCellCompact
import Uniform2752FinalPProductScalarV2

namespace Uniform2754.ChainDetailed.Product

theorem scalarAllOfRange {p : ℕ → Bool} {n : ℕ}
    (h : CellCommon.checkRange 0 n p = true) : (List.range n).all p = true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact CellCommon.checkRange_zero h (List.mem_range.mp hr)

theorem blkOfCuts5 {p : ℕ → Bool} {n : ℕ} (hn : 15 ≤ n)
    (h0 : CellCommon.checkRange 0 2 p = true)
    (h2 : CellCommon.checkRange 2 5 p = true)
    (h5 : CellCommon.checkRange 5 9 p = true)
    (h9 : CellCommon.checkRange 9 15 p = true)
    (h15 : CellCommon.checkRange 15 n p = true) :
    (List.range n).all p = true :=
  scalarAllOfRange <|
    CellCommon.checkRange_join (by omega) (by omega) h0 <|
    CellCommon.checkRange_join (by omega) (by omega) h2 <|
    CellCommon.checkRange_join (by omega) (by omega) h5 <|
    CellCommon.checkRange_join (by omega) hn h9 h15

theorem blkAllOf11 {fl : Uniform2754.Small.Packed.Low} {q u : ℕ} {vt : ℕ → ℕ → ℕ}
    (h0 : checkBlockStep fl q u 0 (vt 0) (vt 1) = true)
    (h1 : checkBlockStep fl q u 1 (vt 1) (vt 2) = true)
    (h2 : checkBlockStep fl q u 2 (vt 2) (vt 3) = true)
    (h3 : checkBlockStep fl q u 3 (vt 3) (vt 4) = true)
    (h4 : checkBlockStep fl q u 4 (vt 4) (vt 5) = true)
    (h5 : checkBlockStep fl q u 5 (vt 5) (vt 6) = true)
    (h6 : checkBlockStep fl q u 6 (vt 6) (vt 7) = true)
    (h7 : checkBlockStep fl q u 7 (vt 7) (vt 8) = true)
    (h8 : checkBlockStep fl q u 8 (vt 8) (vt 9) = true)
    (h9 : checkBlockStep fl q u 9 (vt 9) (vt 10) = true)
    (h10 : checkBlockStep fl q u 10 (vt 10) (vt 11) = true)
    (b : ℕ) (hb : b < 11) :
    checkBlockStep fl q u b (vt b) (vt (b + 1)) = true :=
  match b with
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | 4 => h4
  | 5 => h5
  | 6 => h6
  | 7 => h7
  | 8 => h8
  | 9 => h9
  | 10 => h10
  | _ + 11 => absurd hb (by omega)

#print axioms scalarAllOfRange
#print axioms blkOfCuts5
#print axioms blkAllOf11
end Uniform2754.ChainDetailed.Product
