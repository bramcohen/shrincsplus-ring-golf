import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell18_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `18_32`. -/
abbrev valT_18_32 : ℕ → ℕ → ℕ := Cell18_32.valT_18_32

theorem seed_ok_18_32 :
    ((List.range (18 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (18 - k')) (valT_18_32 11 k')) = true := by
  decide +kernel

private def part0_18_32 := checkRowStep fullLow 32 0 18 (valT_18_32 0) (valT_18_32 1)
private theorem part0_18_32at0 : CellCommon.checkRange 0 2 part0_18_32 = true := by decide +kernel
private theorem part0_18_32at2 : CellCommon.checkRange 2 5 part0_18_32 = true := by decide +kernel
private theorem part0_18_32at5 : CellCommon.checkRange 5 9 part0_18_32 = true := by decide +kernel
private theorem part0_18_32at9 : CellCommon.checkRange 9 15 part0_18_32 = true := by decide +kernel
private theorem part0_18_32at15 : CellCommon.checkRange 15 19 part0_18_32 = true := by decide +kernel
theorem blk0_ok_18_32 :
    checkBlockStep fullLow 18 32 0 (valT_18_32 0) (valT_18_32 1) = true :=
  scalarAllOfRange (p := part0_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part0_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part0_18_32at0, part0_18_32at2, part0_18_32at5, part0_18_32at9, part0_18_32at15, trivial⟩)

private def part1_18_32 := checkRowStep fullLow 32 1 18 (valT_18_32 1) (valT_18_32 2)
private theorem part1_18_32at0 : CellCommon.checkRange 0 2 part1_18_32 = true := by decide +kernel
private theorem part1_18_32at2 : CellCommon.checkRange 2 5 part1_18_32 = true := by decide +kernel
private theorem part1_18_32at5 : CellCommon.checkRange 5 9 part1_18_32 = true := by decide +kernel
private theorem part1_18_32at9 : CellCommon.checkRange 9 15 part1_18_32 = true := by decide +kernel
private theorem part1_18_32at15 : CellCommon.checkRange 15 19 part1_18_32 = true := by decide +kernel
theorem blk1_ok_18_32 :
    checkBlockStep fullLow 18 32 1 (valT_18_32 1) (valT_18_32 2) = true :=
  scalarAllOfRange (p := part1_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part1_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part1_18_32at0, part1_18_32at2, part1_18_32at5, part1_18_32at9, part1_18_32at15, trivial⟩)

private def part2_18_32 := checkRowStep fullLow 32 2 18 (valT_18_32 2) (valT_18_32 3)
private theorem part2_18_32at0 : CellCommon.checkRange 0 2 part2_18_32 = true := by decide +kernel
private theorem part2_18_32at2 : CellCommon.checkRange 2 5 part2_18_32 = true := by decide +kernel
private theorem part2_18_32at5 : CellCommon.checkRange 5 9 part2_18_32 = true := by decide +kernel
private theorem part2_18_32at9 : CellCommon.checkRange 9 15 part2_18_32 = true := by decide +kernel
private theorem part2_18_32at15 : CellCommon.checkRange 15 19 part2_18_32 = true := by decide +kernel
theorem blk2_ok_18_32 :
    checkBlockStep fullLow 18 32 2 (valT_18_32 2) (valT_18_32 3) = true :=
  scalarAllOfRange (p := part2_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part2_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part2_18_32at0, part2_18_32at2, part2_18_32at5, part2_18_32at9, part2_18_32at15, trivial⟩)

private def part3_18_32 := checkRowStep fullLow 32 3 18 (valT_18_32 3) (valT_18_32 4)
private theorem part3_18_32at0 : CellCommon.checkRange 0 2 part3_18_32 = true := by decide +kernel
private theorem part3_18_32at2 : CellCommon.checkRange 2 5 part3_18_32 = true := by decide +kernel
private theorem part3_18_32at5 : CellCommon.checkRange 5 9 part3_18_32 = true := by decide +kernel
private theorem part3_18_32at9 : CellCommon.checkRange 9 15 part3_18_32 = true := by decide +kernel
private theorem part3_18_32at15 : CellCommon.checkRange 15 19 part3_18_32 = true := by decide +kernel
theorem blk3_ok_18_32 :
    checkBlockStep fullLow 18 32 3 (valT_18_32 3) (valT_18_32 4) = true :=
  scalarAllOfRange (p := part3_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part3_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part3_18_32at0, part3_18_32at2, part3_18_32at5, part3_18_32at9, part3_18_32at15, trivial⟩)

private def part4_18_32 := checkRowStep fullLow 32 4 18 (valT_18_32 4) (valT_18_32 5)
private theorem part4_18_32at0 : CellCommon.checkRange 0 2 part4_18_32 = true := by decide +kernel
private theorem part4_18_32at2 : CellCommon.checkRange 2 5 part4_18_32 = true := by decide +kernel
private theorem part4_18_32at5 : CellCommon.checkRange 5 9 part4_18_32 = true := by decide +kernel
private theorem part4_18_32at9 : CellCommon.checkRange 9 15 part4_18_32 = true := by decide +kernel
private theorem part4_18_32at15 : CellCommon.checkRange 15 19 part4_18_32 = true := by decide +kernel
theorem blk4_ok_18_32 :
    checkBlockStep fullLow 18 32 4 (valT_18_32 4) (valT_18_32 5) = true :=
  scalarAllOfRange (p := part4_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part4_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part4_18_32at0, part4_18_32at2, part4_18_32at5, part4_18_32at9, part4_18_32at15, trivial⟩)

private def part5_18_32 := checkRowStep fullLow 32 5 18 (valT_18_32 5) (valT_18_32 6)
private theorem part5_18_32at0 : CellCommon.checkRange 0 2 part5_18_32 = true := by decide +kernel
private theorem part5_18_32at2 : CellCommon.checkRange 2 5 part5_18_32 = true := by decide +kernel
private theorem part5_18_32at5 : CellCommon.checkRange 5 9 part5_18_32 = true := by decide +kernel
private theorem part5_18_32at9 : CellCommon.checkRange 9 15 part5_18_32 = true := by decide +kernel
private theorem part5_18_32at15 : CellCommon.checkRange 15 19 part5_18_32 = true := by decide +kernel
theorem blk5_ok_18_32 :
    checkBlockStep fullLow 18 32 5 (valT_18_32 5) (valT_18_32 6) = true :=
  scalarAllOfRange (p := part5_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part5_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part5_18_32at0, part5_18_32at2, part5_18_32at5, part5_18_32at9, part5_18_32at15, trivial⟩)

private def part6_18_32 := checkRowStep fullLow 32 6 18 (valT_18_32 6) (valT_18_32 7)
private theorem part6_18_32at0 : CellCommon.checkRange 0 2 part6_18_32 = true := by decide +kernel
private theorem part6_18_32at2 : CellCommon.checkRange 2 5 part6_18_32 = true := by decide +kernel
private theorem part6_18_32at5 : CellCommon.checkRange 5 9 part6_18_32 = true := by decide +kernel
private theorem part6_18_32at9 : CellCommon.checkRange 9 15 part6_18_32 = true := by decide +kernel
private theorem part6_18_32at15 : CellCommon.checkRange 15 19 part6_18_32 = true := by decide +kernel
theorem blk6_ok_18_32 :
    checkBlockStep fullLow 18 32 6 (valT_18_32 6) (valT_18_32 7) = true :=
  scalarAllOfRange (p := part6_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part6_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part6_18_32at0, part6_18_32at2, part6_18_32at5, part6_18_32at9, part6_18_32at15, trivial⟩)

private def part7_18_32 := checkRowStep fullLow 32 7 18 (valT_18_32 7) (valT_18_32 8)
private theorem part7_18_32at0 : CellCommon.checkRange 0 2 part7_18_32 = true := by decide +kernel
private theorem part7_18_32at2 : CellCommon.checkRange 2 5 part7_18_32 = true := by decide +kernel
private theorem part7_18_32at5 : CellCommon.checkRange 5 9 part7_18_32 = true := by decide +kernel
private theorem part7_18_32at9 : CellCommon.checkRange 9 15 part7_18_32 = true := by decide +kernel
private theorem part7_18_32at15 : CellCommon.checkRange 15 19 part7_18_32 = true := by decide +kernel
theorem blk7_ok_18_32 :
    checkBlockStep fullLow 18 32 7 (valT_18_32 7) (valT_18_32 8) = true :=
  scalarAllOfRange (p := part7_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part7_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part7_18_32at0, part7_18_32at2, part7_18_32at5, part7_18_32at9, part7_18_32at15, trivial⟩)

private def part8_18_32 := checkRowStep fullLow 32 8 18 (valT_18_32 8) (valT_18_32 9)
private theorem part8_18_32at0 : CellCommon.checkRange 0 2 part8_18_32 = true := by decide +kernel
private theorem part8_18_32at2 : CellCommon.checkRange 2 5 part8_18_32 = true := by decide +kernel
private theorem part8_18_32at5 : CellCommon.checkRange 5 9 part8_18_32 = true := by decide +kernel
private theorem part8_18_32at9 : CellCommon.checkRange 9 15 part8_18_32 = true := by decide +kernel
private theorem part8_18_32at15 : CellCommon.checkRange 15 19 part8_18_32 = true := by decide +kernel
theorem blk8_ok_18_32 :
    checkBlockStep fullLow 18 32 8 (valT_18_32 8) (valT_18_32 9) = true :=
  scalarAllOfRange (p := part8_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part8_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part8_18_32at0, part8_18_32at2, part8_18_32at5, part8_18_32at9, part8_18_32at15, trivial⟩)

private def part9_18_32 := checkRowStep fullLow 32 9 18 (valT_18_32 9) (valT_18_32 10)
private theorem part9_18_32at0 : CellCommon.checkRange 0 2 part9_18_32 = true := by decide +kernel
private theorem part9_18_32at2 : CellCommon.checkRange 2 5 part9_18_32 = true := by decide +kernel
private theorem part9_18_32at5 : CellCommon.checkRange 5 9 part9_18_32 = true := by decide +kernel
private theorem part9_18_32at9 : CellCommon.checkRange 9 15 part9_18_32 = true := by decide +kernel
private theorem part9_18_32at15 : CellCommon.checkRange 15 19 part9_18_32 = true := by decide +kernel
theorem blk9_ok_18_32 :
    checkBlockStep fullLow 18 32 9 (valT_18_32 9) (valT_18_32 10) = true :=
  scalarAllOfRange (p := part9_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part9_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part9_18_32at0, part9_18_32at2, part9_18_32at5, part9_18_32at9, part9_18_32at15, trivial⟩)

private def part10_18_32 := checkRowStep fullLow 32 10 18 (valT_18_32 10) (valT_18_32 11)
private theorem part10_18_32at0 : CellCommon.checkRange 0 2 part10_18_32 = true := by decide +kernel
private theorem part10_18_32at2 : CellCommon.checkRange 2 5 part10_18_32 = true := by decide +kernel
private theorem part10_18_32at5 : CellCommon.checkRange 5 9 part10_18_32 = true := by decide +kernel
private theorem part10_18_32at9 : CellCommon.checkRange 9 15 part10_18_32 = true := by decide +kernel
private theorem part10_18_32at15 : CellCommon.checkRange 15 19 part10_18_32 = true := by decide +kernel
theorem blk10_ok_18_32 :
    checkBlockStep fullLow 18 32 10 (valT_18_32 10) (valT_18_32 11) = true :=
  scalarAllOfRange (p := part10_18_32) (n := 19)
    (CellCommon.checkRange_of_cuts (p := part10_18_32) [2, 5, 9, 15, 19] 0 (by decide)
      ⟨part10_18_32at0, part10_18_32at2, part10_18_32at5, part10_18_32at9, part10_18_32at15, trivial⟩)

theorem blk_all_ok_18_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 18 32 b (valT_18_32 b) (valT_18_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_18_32
  · exact blk1_ok_18_32
  · exact blk2_ok_18_32
  · exact blk3_ok_18_32
  · exact blk4_ok_18_32
  · exact blk5_ok_18_32
  · exact blk6_ok_18_32
  · exact blk7_ok_18_32
  · exact blk8_ok_18_32
  · exact blk9_ok_18_32
  · exact blk10_ok_18_32

theorem root_ok_18_32 :
    ((List.range (18 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_18_32 0 k') (Cell18_32.scalar0_18_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_18_32 :
    checkCellRadii fullLow 18 32 valT_18_32 Cell18_32.rad18_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(18, 32)`. -/
theorem cellScalar_ok_18_32 :
    checkCellScalar fullLow 18 32 valT_18_32 Cell18_32.scalar0_18_32 Cell18_32.rad18_32 = true :=
  cellScalar_of_parts seed_ok_18_32 blk_all_ok_18_32 root_ok_18_32 rad_ok_18_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell18_32.rad18_32` for Product cell `(18, 32)`. -/
theorem fullRadius_18_32 {b : ℕ} (hb : b < 11)
    (s : Fin 18 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_18_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell18_32.rad18_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 18 ≤ 28)
    cellScalar_ok_18_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(18, 32)` (`k = 1`, `i = 17`). -/
theorem scalarRootBound_18_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 18 => nuLawProd (1 : Fin 3) 18 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 18)
      Cell18_32.L18_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 18 ≤ 28) Cell18_32.V18_32 fullLow_template_le
    (cellScalar_ok_18_32 :
      checkCellScalar fullLow 18 (Event.width (1 : Fin 3))
        valT_18_32 Cell18_32.scalar0_18_32 Cell18_32.rad18_32 = true)

end

#print axioms seed_ok_18_32
#print axioms part0_18_32at0
#print axioms part0_18_32at2
#print axioms part0_18_32at5
#print axioms part0_18_32at9
#print axioms part0_18_32at15
#print axioms blk0_ok_18_32
#print axioms part1_18_32at0
#print axioms part1_18_32at2
#print axioms part1_18_32at5
#print axioms part1_18_32at9
#print axioms part1_18_32at15
#print axioms blk1_ok_18_32
#print axioms part2_18_32at0
#print axioms part2_18_32at2
#print axioms part2_18_32at5
#print axioms part2_18_32at9
#print axioms part2_18_32at15
#print axioms blk2_ok_18_32
#print axioms part3_18_32at0
#print axioms part3_18_32at2
#print axioms part3_18_32at5
#print axioms part3_18_32at9
#print axioms part3_18_32at15
#print axioms blk3_ok_18_32
#print axioms part4_18_32at0
#print axioms part4_18_32at2
#print axioms part4_18_32at5
#print axioms part4_18_32at9
#print axioms part4_18_32at15
#print axioms blk4_ok_18_32
#print axioms part5_18_32at0
#print axioms part5_18_32at2
#print axioms part5_18_32at5
#print axioms part5_18_32at9
#print axioms part5_18_32at15
#print axioms blk5_ok_18_32
#print axioms part6_18_32at0
#print axioms part6_18_32at2
#print axioms part6_18_32at5
#print axioms part6_18_32at9
#print axioms part6_18_32at15
#print axioms blk6_ok_18_32
#print axioms part7_18_32at0
#print axioms part7_18_32at2
#print axioms part7_18_32at5
#print axioms part7_18_32at9
#print axioms part7_18_32at15
#print axioms blk7_ok_18_32
#print axioms part8_18_32at0
#print axioms part8_18_32at2
#print axioms part8_18_32at5
#print axioms part8_18_32at9
#print axioms part8_18_32at15
#print axioms blk8_ok_18_32
#print axioms part9_18_32at0
#print axioms part9_18_32at2
#print axioms part9_18_32at5
#print axioms part9_18_32at9
#print axioms part9_18_32at15
#print axioms blk9_ok_18_32
#print axioms part10_18_32at0
#print axioms part10_18_32at2
#print axioms part10_18_32at5
#print axioms part10_18_32at9
#print axioms part10_18_32at15
#print axioms blk10_ok_18_32
#print axioms blk_all_ok_18_32
#print axioms root_ok_18_32
#print axioms rad_ok_18_32
#print axioms cellScalar_ok_18_32
#print axioms fullRadius_18_32
#print axioms scalarRootBound_18_32
end Uniform2754.ChainDetailed.Product
