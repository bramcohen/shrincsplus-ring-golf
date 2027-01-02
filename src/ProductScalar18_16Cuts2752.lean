import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell18_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `18_16`. -/
abbrev valT_18_16 : ℕ → ℕ → ℕ := Cell18_16.valT_18_16

theorem seed_ok_18_16 :
    ((List.range (18 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (18 - k')) (valT_18_16 11 k')) = true := by
  decide +kernel

private def part0_18_16 := checkRowStep fullLow 16 0 18 (valT_18_16 0) (valT_18_16 1)
private theorem part0_18_16at0 : CellCommon.checkRange 0 2 part0_18_16 = true := by decide +kernel
private theorem part0_18_16at2 : CellCommon.checkRange 2 5 part0_18_16 = true := by decide +kernel
private theorem part0_18_16at5 : CellCommon.checkRange 5 9 part0_18_16 = true := by decide +kernel
private theorem part0_18_16at9 : CellCommon.checkRange 9 15 part0_18_16 = true := by decide +kernel
private theorem part0_18_16at15 : CellCommon.checkRange 15 19 part0_18_16 = true := by decide +kernel
theorem blk0_ok_18_16 :
    checkBlockStep fullLow 18 16 0 (valT_18_16 0) (valT_18_16 1) = true :=
  scalarAllOfRange (p := part0_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part0_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part0_18_16at0, part0_18_16at2, part0_18_16at5, part0_18_16at9, part0_18_16at15, trivial⟩)

private def part1_18_16 := checkRowStep fullLow 16 1 18 (valT_18_16 1) (valT_18_16 2)
private theorem part1_18_16at0 : CellCommon.checkRange 0 2 part1_18_16 = true := by decide +kernel
private theorem part1_18_16at2 : CellCommon.checkRange 2 5 part1_18_16 = true := by decide +kernel
private theorem part1_18_16at5 : CellCommon.checkRange 5 9 part1_18_16 = true := by decide +kernel
private theorem part1_18_16at9 : CellCommon.checkRange 9 15 part1_18_16 = true := by decide +kernel
private theorem part1_18_16at15 : CellCommon.checkRange 15 19 part1_18_16 = true := by decide +kernel
theorem blk1_ok_18_16 :
    checkBlockStep fullLow 18 16 1 (valT_18_16 1) (valT_18_16 2) = true :=
  scalarAllOfRange (p := part1_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part1_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part1_18_16at0, part1_18_16at2, part1_18_16at5, part1_18_16at9, part1_18_16at15, trivial⟩)

private def part2_18_16 := checkRowStep fullLow 16 2 18 (valT_18_16 2) (valT_18_16 3)
private theorem part2_18_16at0 : CellCommon.checkRange 0 2 part2_18_16 = true := by decide +kernel
private theorem part2_18_16at2 : CellCommon.checkRange 2 5 part2_18_16 = true := by decide +kernel
private theorem part2_18_16at5 : CellCommon.checkRange 5 9 part2_18_16 = true := by decide +kernel
private theorem part2_18_16at9 : CellCommon.checkRange 9 15 part2_18_16 = true := by decide +kernel
private theorem part2_18_16at15 : CellCommon.checkRange 15 19 part2_18_16 = true := by decide +kernel
theorem blk2_ok_18_16 :
    checkBlockStep fullLow 18 16 2 (valT_18_16 2) (valT_18_16 3) = true :=
  scalarAllOfRange (p := part2_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part2_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part2_18_16at0, part2_18_16at2, part2_18_16at5, part2_18_16at9, part2_18_16at15, trivial⟩)

private def part3_18_16 := checkRowStep fullLow 16 3 18 (valT_18_16 3) (valT_18_16 4)
private theorem part3_18_16at0 : CellCommon.checkRange 0 2 part3_18_16 = true := by decide +kernel
private theorem part3_18_16at2 : CellCommon.checkRange 2 5 part3_18_16 = true := by decide +kernel
private theorem part3_18_16at5 : CellCommon.checkRange 5 9 part3_18_16 = true := by decide +kernel
private theorem part3_18_16at9 : CellCommon.checkRange 9 15 part3_18_16 = true := by decide +kernel
private theorem part3_18_16at15 : CellCommon.checkRange 15 19 part3_18_16 = true := by decide +kernel
theorem blk3_ok_18_16 :
    checkBlockStep fullLow 18 16 3 (valT_18_16 3) (valT_18_16 4) = true :=
  scalarAllOfRange (p := part3_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part3_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part3_18_16at0, part3_18_16at2, part3_18_16at5, part3_18_16at9, part3_18_16at15, trivial⟩)

private def part4_18_16 := checkRowStep fullLow 16 4 18 (valT_18_16 4) (valT_18_16 5)
private theorem part4_18_16at0 : CellCommon.checkRange 0 2 part4_18_16 = true := by decide +kernel
private theorem part4_18_16at2 : CellCommon.checkRange 2 5 part4_18_16 = true := by decide +kernel
private theorem part4_18_16at5 : CellCommon.checkRange 5 9 part4_18_16 = true := by decide +kernel
private theorem part4_18_16at9 : CellCommon.checkRange 9 15 part4_18_16 = true := by decide +kernel
private theorem part4_18_16at15 : CellCommon.checkRange 15 19 part4_18_16 = true := by decide +kernel
theorem blk4_ok_18_16 :
    checkBlockStep fullLow 18 16 4 (valT_18_16 4) (valT_18_16 5) = true :=
  scalarAllOfRange (p := part4_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part4_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part4_18_16at0, part4_18_16at2, part4_18_16at5, part4_18_16at9, part4_18_16at15, trivial⟩)

private def part5_18_16 := checkRowStep fullLow 16 5 18 (valT_18_16 5) (valT_18_16 6)
private theorem part5_18_16at0 : CellCommon.checkRange 0 2 part5_18_16 = true := by decide +kernel
private theorem part5_18_16at2 : CellCommon.checkRange 2 5 part5_18_16 = true := by decide +kernel
private theorem part5_18_16at5 : CellCommon.checkRange 5 9 part5_18_16 = true := by decide +kernel
private theorem part5_18_16at9 : CellCommon.checkRange 9 15 part5_18_16 = true := by decide +kernel
private theorem part5_18_16at15 : CellCommon.checkRange 15 19 part5_18_16 = true := by decide +kernel
theorem blk5_ok_18_16 :
    checkBlockStep fullLow 18 16 5 (valT_18_16 5) (valT_18_16 6) = true :=
  scalarAllOfRange (p := part5_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part5_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part5_18_16at0, part5_18_16at2, part5_18_16at5, part5_18_16at9, part5_18_16at15, trivial⟩)

private def part6_18_16 := checkRowStep fullLow 16 6 18 (valT_18_16 6) (valT_18_16 7)
private theorem part6_18_16at0 : CellCommon.checkRange 0 2 part6_18_16 = true := by decide +kernel
private theorem part6_18_16at2 : CellCommon.checkRange 2 5 part6_18_16 = true := by decide +kernel
private theorem part6_18_16at5 : CellCommon.checkRange 5 9 part6_18_16 = true := by decide +kernel
private theorem part6_18_16at9 : CellCommon.checkRange 9 15 part6_18_16 = true := by decide +kernel
private theorem part6_18_16at15 : CellCommon.checkRange 15 19 part6_18_16 = true := by decide +kernel
theorem blk6_ok_18_16 :
    checkBlockStep fullLow 18 16 6 (valT_18_16 6) (valT_18_16 7) = true :=
  scalarAllOfRange (p := part6_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part6_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part6_18_16at0, part6_18_16at2, part6_18_16at5, part6_18_16at9, part6_18_16at15, trivial⟩)

private def part7_18_16 := checkRowStep fullLow 16 7 18 (valT_18_16 7) (valT_18_16 8)
private theorem part7_18_16at0 : CellCommon.checkRange 0 2 part7_18_16 = true := by decide +kernel
private theorem part7_18_16at2 : CellCommon.checkRange 2 5 part7_18_16 = true := by decide +kernel
private theorem part7_18_16at5 : CellCommon.checkRange 5 9 part7_18_16 = true := by decide +kernel
private theorem part7_18_16at9 : CellCommon.checkRange 9 15 part7_18_16 = true := by decide +kernel
private theorem part7_18_16at15 : CellCommon.checkRange 15 19 part7_18_16 = true := by decide +kernel
theorem blk7_ok_18_16 :
    checkBlockStep fullLow 18 16 7 (valT_18_16 7) (valT_18_16 8) = true :=
  scalarAllOfRange (p := part7_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part7_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part7_18_16at0, part7_18_16at2, part7_18_16at5, part7_18_16at9, part7_18_16at15, trivial⟩)

private def part8_18_16 := checkRowStep fullLow 16 8 18 (valT_18_16 8) (valT_18_16 9)
private theorem part8_18_16at0 : CellCommon.checkRange 0 2 part8_18_16 = true := by decide +kernel
private theorem part8_18_16at2 : CellCommon.checkRange 2 5 part8_18_16 = true := by decide +kernel
private theorem part8_18_16at5 : CellCommon.checkRange 5 9 part8_18_16 = true := by decide +kernel
private theorem part8_18_16at9 : CellCommon.checkRange 9 15 part8_18_16 = true := by decide +kernel
private theorem part8_18_16at15 : CellCommon.checkRange 15 19 part8_18_16 = true := by decide +kernel
theorem blk8_ok_18_16 :
    checkBlockStep fullLow 18 16 8 (valT_18_16 8) (valT_18_16 9) = true :=
  scalarAllOfRange (p := part8_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part8_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part8_18_16at0, part8_18_16at2, part8_18_16at5, part8_18_16at9, part8_18_16at15, trivial⟩)

private def part9_18_16 := checkRowStep fullLow 16 9 18 (valT_18_16 9) (valT_18_16 10)
private theorem part9_18_16at0 : CellCommon.checkRange 0 2 part9_18_16 = true := by decide +kernel
private theorem part9_18_16at2 : CellCommon.checkRange 2 5 part9_18_16 = true := by decide +kernel
private theorem part9_18_16at5 : CellCommon.checkRange 5 9 part9_18_16 = true := by decide +kernel
private theorem part9_18_16at9 : CellCommon.checkRange 9 15 part9_18_16 = true := by decide +kernel
private theorem part9_18_16at15 : CellCommon.checkRange 15 19 part9_18_16 = true := by decide +kernel
theorem blk9_ok_18_16 :
    checkBlockStep fullLow 18 16 9 (valT_18_16 9) (valT_18_16 10) = true :=
  scalarAllOfRange (p := part9_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part9_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part9_18_16at0, part9_18_16at2, part9_18_16at5, part9_18_16at9, part9_18_16at15, trivial⟩)

private def part10_18_16 := checkRowStep fullLow 16 10 18 (valT_18_16 10) (valT_18_16 11)
private theorem part10_18_16at0 : CellCommon.checkRange 0 2 part10_18_16 = true := by decide +kernel
private theorem part10_18_16at2 : CellCommon.checkRange 2 5 part10_18_16 = true := by decide +kernel
private theorem part10_18_16at5 : CellCommon.checkRange 5 9 part10_18_16 = true := by decide +kernel
private theorem part10_18_16at9 : CellCommon.checkRange 9 15 part10_18_16 = true := by decide +kernel
private theorem part10_18_16at15 : CellCommon.checkRange 15 19 part10_18_16 = true := by decide +kernel
theorem blk10_ok_18_16 :
    checkBlockStep fullLow 18 16 10 (valT_18_16 10) (valT_18_16 11) = true :=
  scalarAllOfRange (p := part10_18_16) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part10_18_16) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part10_18_16at0, part10_18_16at2, part10_18_16at5, part10_18_16at9, part10_18_16at15, trivial⟩)

theorem blk_all_ok_18_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 18 16 b (valT_18_16 b) (valT_18_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_18_16
  · exact blk1_ok_18_16
  · exact blk2_ok_18_16
  · exact blk3_ok_18_16
  · exact blk4_ok_18_16
  · exact blk5_ok_18_16
  · exact blk6_ok_18_16
  · exact blk7_ok_18_16
  · exact blk8_ok_18_16
  · exact blk9_ok_18_16
  · exact blk10_ok_18_16

theorem root_ok_18_16 :
    ((List.range (18 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_18_16 0 k') (Cell18_16.scalar0_18_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_18_16 :
    checkCellRadii fullLow 18 16 valT_18_16 Cell18_16.rad18_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(18, 16)`. -/
theorem cellScalar_ok_18_16 :
    checkCellScalar fullLow 18 16 valT_18_16 Cell18_16.scalar0_18_16 Cell18_16.rad18_16 = true :=
  cellScalar_of_parts seed_ok_18_16 blk_all_ok_18_16 root_ok_18_16 rad_ok_18_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell18_16.rad18_16` for Product cell `(18, 16)`. -/
theorem fullRadius_18_16 {b : ℕ} (hb : b < 11)
    (s : Fin 18 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_18_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell18_16.rad18_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 18 ≤ 28)
    cellScalar_ok_18_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(18, 16)` (`k = 0`, `i = 17`). -/
theorem scalarRootBound_18_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 18 => nuLawProd (0 : Fin 3) 18 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 18)
      Cell18_16.L18_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 18 ≤ 28) Cell18_16.V18_16 fullLow_template_le
    (cellScalar_ok_18_16 :
      checkCellScalar fullLow 18 (Event.width (0 : Fin 3))
        valT_18_16 Cell18_16.scalar0_18_16 Cell18_16.rad18_16 = true)

end

#print axioms seed_ok_18_16
#print axioms part0_18_16at0
#print axioms part0_18_16at2
#print axioms part0_18_16at5
#print axioms part0_18_16at9
#print axioms part0_18_16at15
#print axioms blk0_ok_18_16
#print axioms part1_18_16at0
#print axioms part1_18_16at2
#print axioms part1_18_16at5
#print axioms part1_18_16at9
#print axioms part1_18_16at15
#print axioms blk1_ok_18_16
#print axioms part2_18_16at0
#print axioms part2_18_16at2
#print axioms part2_18_16at5
#print axioms part2_18_16at9
#print axioms part2_18_16at15
#print axioms blk2_ok_18_16
#print axioms part3_18_16at0
#print axioms part3_18_16at2
#print axioms part3_18_16at5
#print axioms part3_18_16at9
#print axioms part3_18_16at15
#print axioms blk3_ok_18_16
#print axioms part4_18_16at0
#print axioms part4_18_16at2
#print axioms part4_18_16at5
#print axioms part4_18_16at9
#print axioms part4_18_16at15
#print axioms blk4_ok_18_16
#print axioms part5_18_16at0
#print axioms part5_18_16at2
#print axioms part5_18_16at5
#print axioms part5_18_16at9
#print axioms part5_18_16at15
#print axioms blk5_ok_18_16
#print axioms part6_18_16at0
#print axioms part6_18_16at2
#print axioms part6_18_16at5
#print axioms part6_18_16at9
#print axioms part6_18_16at15
#print axioms blk6_ok_18_16
#print axioms part7_18_16at0
#print axioms part7_18_16at2
#print axioms part7_18_16at5
#print axioms part7_18_16at9
#print axioms part7_18_16at15
#print axioms blk7_ok_18_16
#print axioms part8_18_16at0
#print axioms part8_18_16at2
#print axioms part8_18_16at5
#print axioms part8_18_16at9
#print axioms part8_18_16at15
#print axioms blk8_ok_18_16
#print axioms part9_18_16at0
#print axioms part9_18_16at2
#print axioms part9_18_16at5
#print axioms part9_18_16at9
#print axioms part9_18_16at15
#print axioms blk9_ok_18_16
#print axioms part10_18_16at0
#print axioms part10_18_16at2
#print axioms part10_18_16at5
#print axioms part10_18_16at9
#print axioms part10_18_16at15
#print axioms blk10_ok_18_16
#print axioms blk_all_ok_18_16
#print axioms root_ok_18_16
#print axioms rad_ok_18_16
#print axioms cellScalar_ok_18_16
#print axioms fullRadius_18_16
#print axioms scalarRootBound_18_16
end Uniform2754.ChainDetailed.Product
