import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell21_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `21_16`. -/
abbrev valT_21_16 : ℕ → ℕ → ℕ := Cell21_16.valT_21_16

theorem seed_ok_21_16 :
    ((List.range (21 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (21 - k')) (valT_21_16 11 k')) = true := by
  decide +kernel

private def part0_21_16 := checkRowStep fullLow 16 0 21 (valT_21_16 0) (valT_21_16 1)
private theorem part0_21_16at0 : CellCommon.checkRange 0 2 part0_21_16 = true := by decide +kernel
private theorem part0_21_16at2 : CellCommon.checkRange 2 5 part0_21_16 = true := by decide +kernel
private theorem part0_21_16at5 : CellCommon.checkRange 5 9 part0_21_16 = true := by decide +kernel
private theorem part0_21_16at9 : CellCommon.checkRange 9 15 part0_21_16 = true := by decide +kernel
private theorem part0_21_16at15 : CellCommon.checkRange 15 22 part0_21_16 = true := by decide +kernel
theorem blk0_ok_21_16 :
    checkBlockStep fullLow 21 16 0 (valT_21_16 0) (valT_21_16 1) = true :=
  scalarAllOfRange (p := part0_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part0_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part0_21_16at0, part0_21_16at2, part0_21_16at5, part0_21_16at9, part0_21_16at15, trivial⟩)

private def part1_21_16 := checkRowStep fullLow 16 1 21 (valT_21_16 1) (valT_21_16 2)
private theorem part1_21_16at0 : CellCommon.checkRange 0 2 part1_21_16 = true := by decide +kernel
private theorem part1_21_16at2 : CellCommon.checkRange 2 5 part1_21_16 = true := by decide +kernel
private theorem part1_21_16at5 : CellCommon.checkRange 5 9 part1_21_16 = true := by decide +kernel
private theorem part1_21_16at9 : CellCommon.checkRange 9 15 part1_21_16 = true := by decide +kernel
private theorem part1_21_16at15 : CellCommon.checkRange 15 22 part1_21_16 = true := by decide +kernel
theorem blk1_ok_21_16 :
    checkBlockStep fullLow 21 16 1 (valT_21_16 1) (valT_21_16 2) = true :=
  scalarAllOfRange (p := part1_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part1_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part1_21_16at0, part1_21_16at2, part1_21_16at5, part1_21_16at9, part1_21_16at15, trivial⟩)

private def part2_21_16 := checkRowStep fullLow 16 2 21 (valT_21_16 2) (valT_21_16 3)
private theorem part2_21_16at0 : CellCommon.checkRange 0 2 part2_21_16 = true := by decide +kernel
private theorem part2_21_16at2 : CellCommon.checkRange 2 5 part2_21_16 = true := by decide +kernel
private theorem part2_21_16at5 : CellCommon.checkRange 5 9 part2_21_16 = true := by decide +kernel
private theorem part2_21_16at9 : CellCommon.checkRange 9 15 part2_21_16 = true := by decide +kernel
private theorem part2_21_16at15 : CellCommon.checkRange 15 22 part2_21_16 = true := by decide +kernel
theorem blk2_ok_21_16 :
    checkBlockStep fullLow 21 16 2 (valT_21_16 2) (valT_21_16 3) = true :=
  scalarAllOfRange (p := part2_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part2_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part2_21_16at0, part2_21_16at2, part2_21_16at5, part2_21_16at9, part2_21_16at15, trivial⟩)

private def part3_21_16 := checkRowStep fullLow 16 3 21 (valT_21_16 3) (valT_21_16 4)
private theorem part3_21_16at0 : CellCommon.checkRange 0 2 part3_21_16 = true := by decide +kernel
private theorem part3_21_16at2 : CellCommon.checkRange 2 5 part3_21_16 = true := by decide +kernel
private theorem part3_21_16at5 : CellCommon.checkRange 5 9 part3_21_16 = true := by decide +kernel
private theorem part3_21_16at9 : CellCommon.checkRange 9 15 part3_21_16 = true := by decide +kernel
private theorem part3_21_16at15 : CellCommon.checkRange 15 22 part3_21_16 = true := by decide +kernel
theorem blk3_ok_21_16 :
    checkBlockStep fullLow 21 16 3 (valT_21_16 3) (valT_21_16 4) = true :=
  scalarAllOfRange (p := part3_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part3_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part3_21_16at0, part3_21_16at2, part3_21_16at5, part3_21_16at9, part3_21_16at15, trivial⟩)

private def part4_21_16 := checkRowStep fullLow 16 4 21 (valT_21_16 4) (valT_21_16 5)
private theorem part4_21_16at0 : CellCommon.checkRange 0 2 part4_21_16 = true := by decide +kernel
private theorem part4_21_16at2 : CellCommon.checkRange 2 5 part4_21_16 = true := by decide +kernel
private theorem part4_21_16at5 : CellCommon.checkRange 5 9 part4_21_16 = true := by decide +kernel
private theorem part4_21_16at9 : CellCommon.checkRange 9 15 part4_21_16 = true := by decide +kernel
private theorem part4_21_16at15 : CellCommon.checkRange 15 22 part4_21_16 = true := by decide +kernel
theorem blk4_ok_21_16 :
    checkBlockStep fullLow 21 16 4 (valT_21_16 4) (valT_21_16 5) = true :=
  scalarAllOfRange (p := part4_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part4_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part4_21_16at0, part4_21_16at2, part4_21_16at5, part4_21_16at9, part4_21_16at15, trivial⟩)

private def part5_21_16 := checkRowStep fullLow 16 5 21 (valT_21_16 5) (valT_21_16 6)
private theorem part5_21_16at0 : CellCommon.checkRange 0 2 part5_21_16 = true := by decide +kernel
private theorem part5_21_16at2 : CellCommon.checkRange 2 5 part5_21_16 = true := by decide +kernel
private theorem part5_21_16at5 : CellCommon.checkRange 5 9 part5_21_16 = true := by decide +kernel
private theorem part5_21_16at9 : CellCommon.checkRange 9 15 part5_21_16 = true := by decide +kernel
private theorem part5_21_16at15 : CellCommon.checkRange 15 22 part5_21_16 = true := by decide +kernel
theorem blk5_ok_21_16 :
    checkBlockStep fullLow 21 16 5 (valT_21_16 5) (valT_21_16 6) = true :=
  scalarAllOfRange (p := part5_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part5_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part5_21_16at0, part5_21_16at2, part5_21_16at5, part5_21_16at9, part5_21_16at15, trivial⟩)

private def part6_21_16 := checkRowStep fullLow 16 6 21 (valT_21_16 6) (valT_21_16 7)
private theorem part6_21_16at0 : CellCommon.checkRange 0 2 part6_21_16 = true := by decide +kernel
private theorem part6_21_16at2 : CellCommon.checkRange 2 5 part6_21_16 = true := by decide +kernel
private theorem part6_21_16at5 : CellCommon.checkRange 5 9 part6_21_16 = true := by decide +kernel
private theorem part6_21_16at9 : CellCommon.checkRange 9 15 part6_21_16 = true := by decide +kernel
private theorem part6_21_16at15 : CellCommon.checkRange 15 22 part6_21_16 = true := by decide +kernel
theorem blk6_ok_21_16 :
    checkBlockStep fullLow 21 16 6 (valT_21_16 6) (valT_21_16 7) = true :=
  scalarAllOfRange (p := part6_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part6_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part6_21_16at0, part6_21_16at2, part6_21_16at5, part6_21_16at9, part6_21_16at15, trivial⟩)

private def part7_21_16 := checkRowStep fullLow 16 7 21 (valT_21_16 7) (valT_21_16 8)
private theorem part7_21_16at0 : CellCommon.checkRange 0 2 part7_21_16 = true := by decide +kernel
private theorem part7_21_16at2 : CellCommon.checkRange 2 5 part7_21_16 = true := by decide +kernel
private theorem part7_21_16at5 : CellCommon.checkRange 5 9 part7_21_16 = true := by decide +kernel
private theorem part7_21_16at9 : CellCommon.checkRange 9 15 part7_21_16 = true := by decide +kernel
private theorem part7_21_16at15 : CellCommon.checkRange 15 22 part7_21_16 = true := by decide +kernel
theorem blk7_ok_21_16 :
    checkBlockStep fullLow 21 16 7 (valT_21_16 7) (valT_21_16 8) = true :=
  scalarAllOfRange (p := part7_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part7_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part7_21_16at0, part7_21_16at2, part7_21_16at5, part7_21_16at9, part7_21_16at15, trivial⟩)

private def part8_21_16 := checkRowStep fullLow 16 8 21 (valT_21_16 8) (valT_21_16 9)
private theorem part8_21_16at0 : CellCommon.checkRange 0 2 part8_21_16 = true := by decide +kernel
private theorem part8_21_16at2 : CellCommon.checkRange 2 5 part8_21_16 = true := by decide +kernel
private theorem part8_21_16at5 : CellCommon.checkRange 5 9 part8_21_16 = true := by decide +kernel
private theorem part8_21_16at9 : CellCommon.checkRange 9 15 part8_21_16 = true := by decide +kernel
private theorem part8_21_16at15 : CellCommon.checkRange 15 22 part8_21_16 = true := by decide +kernel
theorem blk8_ok_21_16 :
    checkBlockStep fullLow 21 16 8 (valT_21_16 8) (valT_21_16 9) = true :=
  scalarAllOfRange (p := part8_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part8_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part8_21_16at0, part8_21_16at2, part8_21_16at5, part8_21_16at9, part8_21_16at15, trivial⟩)

private def part9_21_16 := checkRowStep fullLow 16 9 21 (valT_21_16 9) (valT_21_16 10)
private theorem part9_21_16at0 : CellCommon.checkRange 0 2 part9_21_16 = true := by decide +kernel
private theorem part9_21_16at2 : CellCommon.checkRange 2 5 part9_21_16 = true := by decide +kernel
private theorem part9_21_16at5 : CellCommon.checkRange 5 9 part9_21_16 = true := by decide +kernel
private theorem part9_21_16at9 : CellCommon.checkRange 9 15 part9_21_16 = true := by decide +kernel
private theorem part9_21_16at15 : CellCommon.checkRange 15 22 part9_21_16 = true := by decide +kernel
theorem blk9_ok_21_16 :
    checkBlockStep fullLow 21 16 9 (valT_21_16 9) (valT_21_16 10) = true :=
  scalarAllOfRange (p := part9_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part9_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part9_21_16at0, part9_21_16at2, part9_21_16at5, part9_21_16at9, part9_21_16at15, trivial⟩)

private def part10_21_16 := checkRowStep fullLow 16 10 21 (valT_21_16 10) (valT_21_16 11)
private theorem part10_21_16at0 : CellCommon.checkRange 0 2 part10_21_16 = true := by decide +kernel
private theorem part10_21_16at2 : CellCommon.checkRange 2 5 part10_21_16 = true := by decide +kernel
private theorem part10_21_16at5 : CellCommon.checkRange 5 9 part10_21_16 = true := by decide +kernel
private theorem part10_21_16at9 : CellCommon.checkRange 9 15 part10_21_16 = true := by decide +kernel
private theorem part10_21_16at15 : CellCommon.checkRange 15 22 part10_21_16 = true := by decide +kernel
theorem blk10_ok_21_16 :
    checkBlockStep fullLow 21 16 10 (valT_21_16 10) (valT_21_16 11) = true :=
  scalarAllOfRange (p := part10_21_16) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part10_21_16) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part10_21_16at0, part10_21_16at2, part10_21_16at5, part10_21_16at9, part10_21_16at15, trivial⟩)

theorem blk_all_ok_21_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 21 16 b (valT_21_16 b) (valT_21_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_21_16
  · exact blk1_ok_21_16
  · exact blk2_ok_21_16
  · exact blk3_ok_21_16
  · exact blk4_ok_21_16
  · exact blk5_ok_21_16
  · exact blk6_ok_21_16
  · exact blk7_ok_21_16
  · exact blk8_ok_21_16
  · exact blk9_ok_21_16
  · exact blk10_ok_21_16

theorem root_ok_21_16 :
    ((List.range (21 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_21_16 0 k') (Cell21_16.scalar0_21_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_21_16 :
    checkCellRadii fullLow 21 16 valT_21_16 Cell21_16.rad21_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(21, 16)`. -/
theorem cellScalar_ok_21_16 :
    checkCellScalar fullLow 21 16 valT_21_16 Cell21_16.scalar0_21_16 Cell21_16.rad21_16 = true :=
  cellScalar_of_parts seed_ok_21_16 blk_all_ok_21_16 root_ok_21_16 rad_ok_21_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell21_16.rad21_16` for Product cell `(21, 16)`. -/
theorem fullRadius_21_16 {b : ℕ} (hb : b < 11)
    (s : Fin 21 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_21_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell21_16.rad21_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 21 ≤ 28)
    cellScalar_ok_21_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(21, 16)` (`k = 0`, `i = 20`). -/
theorem scalarRootBound_21_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 21 => nuLawProd (0 : Fin 3) 21 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 21)
      Cell21_16.L21_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 21 ≤ 28) Cell21_16.V21_16 fullLow_template_le
    (cellScalar_ok_21_16 :
      checkCellScalar fullLow 21 (Event.width (0 : Fin 3))
        valT_21_16 Cell21_16.scalar0_21_16 Cell21_16.rad21_16 = true)

end

#print axioms seed_ok_21_16
#print axioms part0_21_16at0
#print axioms part0_21_16at2
#print axioms part0_21_16at5
#print axioms part0_21_16at9
#print axioms part0_21_16at15
#print axioms blk0_ok_21_16
#print axioms part1_21_16at0
#print axioms part1_21_16at2
#print axioms part1_21_16at5
#print axioms part1_21_16at9
#print axioms part1_21_16at15
#print axioms blk1_ok_21_16
#print axioms part2_21_16at0
#print axioms part2_21_16at2
#print axioms part2_21_16at5
#print axioms part2_21_16at9
#print axioms part2_21_16at15
#print axioms blk2_ok_21_16
#print axioms part3_21_16at0
#print axioms part3_21_16at2
#print axioms part3_21_16at5
#print axioms part3_21_16at9
#print axioms part3_21_16at15
#print axioms blk3_ok_21_16
#print axioms part4_21_16at0
#print axioms part4_21_16at2
#print axioms part4_21_16at5
#print axioms part4_21_16at9
#print axioms part4_21_16at15
#print axioms blk4_ok_21_16
#print axioms part5_21_16at0
#print axioms part5_21_16at2
#print axioms part5_21_16at5
#print axioms part5_21_16at9
#print axioms part5_21_16at15
#print axioms blk5_ok_21_16
#print axioms part6_21_16at0
#print axioms part6_21_16at2
#print axioms part6_21_16at5
#print axioms part6_21_16at9
#print axioms part6_21_16at15
#print axioms blk6_ok_21_16
#print axioms part7_21_16at0
#print axioms part7_21_16at2
#print axioms part7_21_16at5
#print axioms part7_21_16at9
#print axioms part7_21_16at15
#print axioms blk7_ok_21_16
#print axioms part8_21_16at0
#print axioms part8_21_16at2
#print axioms part8_21_16at5
#print axioms part8_21_16at9
#print axioms part8_21_16at15
#print axioms blk8_ok_21_16
#print axioms part9_21_16at0
#print axioms part9_21_16at2
#print axioms part9_21_16at5
#print axioms part9_21_16at9
#print axioms part9_21_16at15
#print axioms blk9_ok_21_16
#print axioms part10_21_16at0
#print axioms part10_21_16at2
#print axioms part10_21_16at5
#print axioms part10_21_16at9
#print axioms part10_21_16at15
#print axioms blk10_ok_21_16
#print axioms blk_all_ok_21_16
#print axioms root_ok_21_16
#print axioms rad_ok_21_16
#print axioms cellScalar_ok_21_16
#print axioms fullRadius_21_16
#print axioms scalarRootBound_21_16
end Uniform2754.ChainDetailed.Product
