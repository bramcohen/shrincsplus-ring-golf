import Uniform2752InteriorBandSieveBinsTab

namespace Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSievePacked
open Uniform2752InteriorBandSieveBinsPack Uniform2752InteriorBandSieveAggLookup

private def cellGood (i : Nat) (rows : Rows) (eta M col : Nat) : Bool :=
  let column := colRow (keyRows rows M eta) col
  Desc 129 column &&
    column.all (fun x => decide (x.2 < 2 ^ 288)) &&
    (rowN i M eta col == encW 288 column)

/-- Check three sizes and seven columns of the given eta class. -/
def goodRect (i : Nat) (rows : Rows) (eta mBlock colBlock : Nat) : Bool :=
  (List.range 3).all fun m =>
    let M := 3 * mBlock + m
    if M < 34 then
      (List.range 7).all fun k => cellGood i rows eta M (7 * colBlock + k)
    else true

private theorem cellGood_of_rect (i : Nat) (rows : Rows) (eta M col : Nat)
    (hM : M < 34)
    (h : goodRect i rows eta (M / 3) (col / 7) = true) :
    cellGood i rows eta M col = true := by
  have hsize : 3 * (M / 3) + M % 3 = M := by omega
  have hcol : 7 * (col / 7) + col % 7 = col := by omega
  have hm : M % 3 ∈ List.range 3 := List.mem_range.mpr (by omega)
  have hk : col % 7 ∈ List.range 7 := List.mem_range.mpr (by omega)
  unfold goodRect at h
  have hrow := List.all_eq_true.mp h (M % 3) hm
  simp only [hsize, if_pos hM] at hrow
  simpa only [hcol] using List.all_eq_true.mp hrow (col % 7) hk

theorem goodE_of_rects (i : Nat) (rows : Rows) (eta part : Nat)
    (h : ∀ mBlock < 12, ∀ colBlock < 3, goodRect i rows eta mBlock colBlock = true) :
    goodE i rows eta part = true := by
  unfold goodE
  apply List.all_eq_true.mpr
  intro M hM
  change ((M / 12 != part) || (List.range 21).all (cellGood i rows eta M)) = true
  by_cases hpart : M / 12 = part
  · have hsize := List.mem_range.mp hM
    have hrow : (List.range 21).all (cellGood i rows eta M) = true := by
      apply List.all_eq_true.mpr
      intro col hmem
      have hcol := List.mem_range.mp hmem
      exact cellGood_of_rect i rows eta M col hsize (h (M / 3) (by omega) (col / 7) (by omega))
    simp [hpart, hrow]
  · simp [hpart]

end Uniform2752InteriorBandSieveBinsTab
