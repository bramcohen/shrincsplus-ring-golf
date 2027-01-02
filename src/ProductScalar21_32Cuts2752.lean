import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell21_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `21_32`. -/
abbrev valT_21_32 : ℕ → ℕ → ℕ := Cell21_32.valT_21_32

theorem seed_ok_21_32 :
    ((List.range (21 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (21 - k')) (valT_21_32 11 k')) = true := by
  decide +kernel

private def part0_21_32 := checkRowStep fullLow 32 0 21 (valT_21_32 0) (valT_21_32 1)
private theorem part0_21_32at0 : CellCommon.checkRange 0 2 part0_21_32 = true := by decide +kernel
private theorem part0_21_32at2 : CellCommon.checkRange 2 5 part0_21_32 = true := by decide +kernel
private theorem part0_21_32at5 : CellCommon.checkRange 5 9 part0_21_32 = true := by decide +kernel
private theorem part0_21_32at9 : CellCommon.checkRange 9 15 part0_21_32 = true := by decide +kernel
private theorem part0_21_32at15 : CellCommon.checkRange 15 22 part0_21_32 = true := by decide +kernel
theorem blk0_ok_21_32 :
    checkBlockStep fullLow 21 32 0 (valT_21_32 0) (valT_21_32 1) = true :=
  scalarAllOfRange (p := part0_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part0_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part0_21_32at0, part0_21_32at2, part0_21_32at5, part0_21_32at9, part0_21_32at15, trivial⟩)

private def part1_21_32 := checkRowStep fullLow 32 1 21 (valT_21_32 1) (valT_21_32 2)
private theorem part1_21_32at0 : CellCommon.checkRange 0 2 part1_21_32 = true := by decide +kernel
private theorem part1_21_32at2 : CellCommon.checkRange 2 5 part1_21_32 = true := by decide +kernel
private theorem part1_21_32at5 : CellCommon.checkRange 5 9 part1_21_32 = true := by decide +kernel
private theorem part1_21_32at9 : CellCommon.checkRange 9 15 part1_21_32 = true := by decide +kernel
private theorem part1_21_32at15 : CellCommon.checkRange 15 22 part1_21_32 = true := by decide +kernel
theorem blk1_ok_21_32 :
    checkBlockStep fullLow 21 32 1 (valT_21_32 1) (valT_21_32 2) = true :=
  scalarAllOfRange (p := part1_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part1_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part1_21_32at0, part1_21_32at2, part1_21_32at5, part1_21_32at9, part1_21_32at15, trivial⟩)

private def part2_21_32 := checkRowStep fullLow 32 2 21 (valT_21_32 2) (valT_21_32 3)
private theorem part2_21_32at0 : CellCommon.checkRange 0 2 part2_21_32 = true := by decide +kernel
private theorem part2_21_32at2 : CellCommon.checkRange 2 5 part2_21_32 = true := by decide +kernel
private theorem part2_21_32at5 : CellCommon.checkRange 5 9 part2_21_32 = true := by decide +kernel
private theorem part2_21_32at9 : CellCommon.checkRange 9 15 part2_21_32 = true := by decide +kernel
private theorem part2_21_32at15 : CellCommon.checkRange 15 22 part2_21_32 = true := by decide +kernel
theorem blk2_ok_21_32 :
    checkBlockStep fullLow 21 32 2 (valT_21_32 2) (valT_21_32 3) = true :=
  scalarAllOfRange (p := part2_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part2_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part2_21_32at0, part2_21_32at2, part2_21_32at5, part2_21_32at9, part2_21_32at15, trivial⟩)

private def part3_21_32 := checkRowStep fullLow 32 3 21 (valT_21_32 3) (valT_21_32 4)
private theorem part3_21_32at0 : CellCommon.checkRange 0 2 part3_21_32 = true := by decide +kernel
private theorem part3_21_32at2 : CellCommon.checkRange 2 5 part3_21_32 = true := by decide +kernel
private theorem part3_21_32at5 : CellCommon.checkRange 5 9 part3_21_32 = true := by decide +kernel
private theorem part3_21_32at9 : CellCommon.checkRange 9 15 part3_21_32 = true := by decide +kernel
private theorem part3_21_32at15 : CellCommon.checkRange 15 22 part3_21_32 = true := by decide +kernel
theorem blk3_ok_21_32 :
    checkBlockStep fullLow 21 32 3 (valT_21_32 3) (valT_21_32 4) = true :=
  scalarAllOfRange (p := part3_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part3_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part3_21_32at0, part3_21_32at2, part3_21_32at5, part3_21_32at9, part3_21_32at15, trivial⟩)

private def part4_21_32 := checkRowStep fullLow 32 4 21 (valT_21_32 4) (valT_21_32 5)
private theorem part4_21_32at0 : CellCommon.checkRange 0 2 part4_21_32 = true := by decide +kernel
private theorem part4_21_32at2 : CellCommon.checkRange 2 5 part4_21_32 = true := by decide +kernel
private theorem part4_21_32at5 : CellCommon.checkRange 5 9 part4_21_32 = true := by decide +kernel
private theorem part4_21_32at9 : CellCommon.checkRange 9 15 part4_21_32 = true := by decide +kernel
private theorem part4_21_32at15 : CellCommon.checkRange 15 22 part4_21_32 = true := by decide +kernel
theorem blk4_ok_21_32 :
    checkBlockStep fullLow 21 32 4 (valT_21_32 4) (valT_21_32 5) = true :=
  scalarAllOfRange (p := part4_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part4_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part4_21_32at0, part4_21_32at2, part4_21_32at5, part4_21_32at9, part4_21_32at15, trivial⟩)

private def part5_21_32 := checkRowStep fullLow 32 5 21 (valT_21_32 5) (valT_21_32 6)
private theorem part5_21_32at0 : CellCommon.checkRange 0 2 part5_21_32 = true := by decide +kernel
private theorem part5_21_32at2 : CellCommon.checkRange 2 5 part5_21_32 = true := by decide +kernel
private theorem part5_21_32at5 : CellCommon.checkRange 5 9 part5_21_32 = true := by decide +kernel
private theorem part5_21_32at9 : CellCommon.checkRange 9 15 part5_21_32 = true := by decide +kernel
private theorem part5_21_32at15 : CellCommon.checkRange 15 22 part5_21_32 = true := by decide +kernel
theorem blk5_ok_21_32 :
    checkBlockStep fullLow 21 32 5 (valT_21_32 5) (valT_21_32 6) = true :=
  scalarAllOfRange (p := part5_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part5_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part5_21_32at0, part5_21_32at2, part5_21_32at5, part5_21_32at9, part5_21_32at15, trivial⟩)

private def part6_21_32 := checkRowStep fullLow 32 6 21 (valT_21_32 6) (valT_21_32 7)
private theorem part6_21_32at0 : CellCommon.checkRange 0 2 part6_21_32 = true := by decide +kernel
private theorem part6_21_32at2 : CellCommon.checkRange 2 5 part6_21_32 = true := by decide +kernel
private theorem part6_21_32at5 : CellCommon.checkRange 5 9 part6_21_32 = true := by decide +kernel
private theorem part6_21_32at9 : CellCommon.checkRange 9 15 part6_21_32 = true := by decide +kernel
private theorem part6_21_32at15 : CellCommon.checkRange 15 22 part6_21_32 = true := by decide +kernel
theorem blk6_ok_21_32 :
    checkBlockStep fullLow 21 32 6 (valT_21_32 6) (valT_21_32 7) = true :=
  scalarAllOfRange (p := part6_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part6_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part6_21_32at0, part6_21_32at2, part6_21_32at5, part6_21_32at9, part6_21_32at15, trivial⟩)

private def part7_21_32 := checkRowStep fullLow 32 7 21 (valT_21_32 7) (valT_21_32 8)
private theorem part7_21_32at0 : CellCommon.checkRange 0 2 part7_21_32 = true := by decide +kernel
private theorem part7_21_32at2 : CellCommon.checkRange 2 5 part7_21_32 = true := by decide +kernel
private theorem part7_21_32at5 : CellCommon.checkRange 5 9 part7_21_32 = true := by decide +kernel
private theorem part7_21_32at9 : CellCommon.checkRange 9 15 part7_21_32 = true := by decide +kernel
private theorem part7_21_32at15 : CellCommon.checkRange 15 22 part7_21_32 = true := by decide +kernel
theorem blk7_ok_21_32 :
    checkBlockStep fullLow 21 32 7 (valT_21_32 7) (valT_21_32 8) = true :=
  scalarAllOfRange (p := part7_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part7_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part7_21_32at0, part7_21_32at2, part7_21_32at5, part7_21_32at9, part7_21_32at15, trivial⟩)

private def part8_21_32 := checkRowStep fullLow 32 8 21 (valT_21_32 8) (valT_21_32 9)
private theorem part8_21_32at0 : CellCommon.checkRange 0 2 part8_21_32 = true := by decide +kernel
private theorem part8_21_32at2 : CellCommon.checkRange 2 5 part8_21_32 = true := by decide +kernel
private theorem part8_21_32at5 : CellCommon.checkRange 5 9 part8_21_32 = true := by decide +kernel
private theorem part8_21_32at9 : CellCommon.checkRange 9 15 part8_21_32 = true := by decide +kernel
private theorem part8_21_32at15 : CellCommon.checkRange 15 22 part8_21_32 = true := by decide +kernel
theorem blk8_ok_21_32 :
    checkBlockStep fullLow 21 32 8 (valT_21_32 8) (valT_21_32 9) = true :=
  scalarAllOfRange (p := part8_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part8_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part8_21_32at0, part8_21_32at2, part8_21_32at5, part8_21_32at9, part8_21_32at15, trivial⟩)

private def part9_21_32 := checkRowStep fullLow 32 9 21 (valT_21_32 9) (valT_21_32 10)
private theorem part9_21_32at0 : CellCommon.checkRange 0 2 part9_21_32 = true := by decide +kernel
private theorem part9_21_32at2 : CellCommon.checkRange 2 5 part9_21_32 = true := by decide +kernel
private theorem part9_21_32at5 : CellCommon.checkRange 5 9 part9_21_32 = true := by decide +kernel
private theorem part9_21_32at9 : CellCommon.checkRange 9 15 part9_21_32 = true := by decide +kernel
private theorem part9_21_32at15 : CellCommon.checkRange 15 22 part9_21_32 = true := by decide +kernel
theorem blk9_ok_21_32 :
    checkBlockStep fullLow 21 32 9 (valT_21_32 9) (valT_21_32 10) = true :=
  scalarAllOfRange (p := part9_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part9_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part9_21_32at0, part9_21_32at2, part9_21_32at5, part9_21_32at9, part9_21_32at15, trivial⟩)

private def part10_21_32 := checkRowStep fullLow 32 10 21 (valT_21_32 10) (valT_21_32 11)
private theorem part10_21_32at0 : CellCommon.checkRange 0 2 part10_21_32 = true := by decide +kernel
private theorem part10_21_32at2 : CellCommon.checkRange 2 5 part10_21_32 = true := by decide +kernel
private theorem part10_21_32at5 : CellCommon.checkRange 5 9 part10_21_32 = true := by decide +kernel
private theorem part10_21_32at9 : CellCommon.checkRange 9 15 part10_21_32 = true := by decide +kernel
private theorem part10_21_32at15 : CellCommon.checkRange 15 22 part10_21_32 = true := by decide +kernel
theorem blk10_ok_21_32 :
    checkBlockStep fullLow 21 32 10 (valT_21_32 10) (valT_21_32 11) = true :=
  scalarAllOfRange (p := part10_21_32) (n := 22)
    (CellCommon.checkRange_of_cuts (p := part10_21_32) [2, 5, 9, 15, 22] 0 (by decide)
      ⟨part10_21_32at0, part10_21_32at2, part10_21_32at5, part10_21_32at9, part10_21_32at15, trivial⟩)

theorem blk_all_ok_21_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 21 32 b (valT_21_32 b) (valT_21_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_21_32
  · exact blk1_ok_21_32
  · exact blk2_ok_21_32
  · exact blk3_ok_21_32
  · exact blk4_ok_21_32
  · exact blk5_ok_21_32
  · exact blk6_ok_21_32
  · exact blk7_ok_21_32
  · exact blk8_ok_21_32
  · exact blk9_ok_21_32
  · exact blk10_ok_21_32

theorem root_ok_21_32 :
    ((List.range (21 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_21_32 0 k') (Cell21_32.scalar0_21_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_21_32 :
    checkCellRadii fullLow 21 32 valT_21_32 Cell21_32.rad21_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(21, 32)`. -/
theorem cellScalar_ok_21_32 :
    checkCellScalar fullLow 21 32 valT_21_32 Cell21_32.scalar0_21_32 Cell21_32.rad21_32 = true :=
  cellScalar_of_parts seed_ok_21_32 blk_all_ok_21_32 root_ok_21_32 rad_ok_21_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell21_32.rad21_32` for Product cell `(21, 32)`. -/
theorem fullRadius_21_32 {b : ℕ} (hb : b < 11)
    (s : Fin 21 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_21_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell21_32.rad21_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 21 ≤ 28)
    cellScalar_ok_21_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(21, 32)` (`k = 1`, `i = 20`). -/
theorem scalarRootBound_21_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 21 => nuLawProd (1 : Fin 3) 21 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 21)
      Cell21_32.L21_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 21 ≤ 28) Cell21_32.V21_32 fullLow_template_le
    (cellScalar_ok_21_32 :
      checkCellScalar fullLow 21 (Event.width (1 : Fin 3))
        valT_21_32 Cell21_32.scalar0_21_32 Cell21_32.rad21_32 = true)

end

#print axioms seed_ok_21_32
#print axioms part0_21_32at0
#print axioms part0_21_32at2
#print axioms part0_21_32at5
#print axioms part0_21_32at9
#print axioms part0_21_32at15
#print axioms blk0_ok_21_32
#print axioms part1_21_32at0
#print axioms part1_21_32at2
#print axioms part1_21_32at5
#print axioms part1_21_32at9
#print axioms part1_21_32at15
#print axioms blk1_ok_21_32
#print axioms part2_21_32at0
#print axioms part2_21_32at2
#print axioms part2_21_32at5
#print axioms part2_21_32at9
#print axioms part2_21_32at15
#print axioms blk2_ok_21_32
#print axioms part3_21_32at0
#print axioms part3_21_32at2
#print axioms part3_21_32at5
#print axioms part3_21_32at9
#print axioms part3_21_32at15
#print axioms blk3_ok_21_32
#print axioms part4_21_32at0
#print axioms part4_21_32at2
#print axioms part4_21_32at5
#print axioms part4_21_32at9
#print axioms part4_21_32at15
#print axioms blk4_ok_21_32
#print axioms part5_21_32at0
#print axioms part5_21_32at2
#print axioms part5_21_32at5
#print axioms part5_21_32at9
#print axioms part5_21_32at15
#print axioms blk5_ok_21_32
#print axioms part6_21_32at0
#print axioms part6_21_32at2
#print axioms part6_21_32at5
#print axioms part6_21_32at9
#print axioms part6_21_32at15
#print axioms blk6_ok_21_32
#print axioms part7_21_32at0
#print axioms part7_21_32at2
#print axioms part7_21_32at5
#print axioms part7_21_32at9
#print axioms part7_21_32at15
#print axioms blk7_ok_21_32
#print axioms part8_21_32at0
#print axioms part8_21_32at2
#print axioms part8_21_32at5
#print axioms part8_21_32at9
#print axioms part8_21_32at15
#print axioms blk8_ok_21_32
#print axioms part9_21_32at0
#print axioms part9_21_32at2
#print axioms part9_21_32at5
#print axioms part9_21_32at9
#print axioms part9_21_32at15
#print axioms blk9_ok_21_32
#print axioms part10_21_32at0
#print axioms part10_21_32at2
#print axioms part10_21_32at5
#print axioms part10_21_32at9
#print axioms part10_21_32at15
#print axioms blk10_ok_21_32
#print axioms blk_all_ok_21_32
#print axioms root_ok_21_32
#print axioms rad_ok_21_32
#print axioms cellScalar_ok_21_32
#print axioms fullRadius_21_32
#print axioms scalarRootBound_21_32
end Uniform2754.ChainDetailed.Product
