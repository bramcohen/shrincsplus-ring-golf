import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell20_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `20_16`. -/
abbrev valT_20_16 : ℕ → ℕ → ℕ := Cell20_16.valT_20_16

theorem seed_ok_20_16 :
    ((List.range (20 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (20 - k')) (valT_20_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_20_16 : checkBlockStep fullLow 20 16 0 (valT_20_16 0) (valT_20_16 1) = true :=
  blkOf (checkRowStep fullLow 16 0 20 (valT_20_16 0) (valT_20_16 1)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk1_ok_20_16 : checkBlockStep fullLow 20 16 1 (valT_20_16 1) (valT_20_16 2) = true :=
  blkOf (checkRowStep fullLow 16 1 20 (valT_20_16 1) (valT_20_16 2)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk2_ok_20_16 : checkBlockStep fullLow 20 16 2 (valT_20_16 2) (valT_20_16 3) = true :=
  blkOf (checkRowStep fullLow 16 2 20 (valT_20_16 2) (valT_20_16 3)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk3_ok_20_16 : checkBlockStep fullLow 20 16 3 (valT_20_16 3) (valT_20_16 4) = true :=
  blkOf (checkRowStep fullLow 16 3 20 (valT_20_16 3) (valT_20_16 4)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk4_ok_20_16 : checkBlockStep fullLow 20 16 4 (valT_20_16 4) (valT_20_16 5) = true :=
  blkOf (checkRowStep fullLow 16 4 20 (valT_20_16 4) (valT_20_16 5)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk5_ok_20_16 : checkBlockStep fullLow 20 16 5 (valT_20_16 5) (valT_20_16 6) = true :=
  blkOf (checkRowStep fullLow 16 5 20 (valT_20_16 5) (valT_20_16 6)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk6_ok_20_16 : checkBlockStep fullLow 20 16 6 (valT_20_16 6) (valT_20_16 7) = true :=
  blkOf (checkRowStep fullLow 16 6 20 (valT_20_16 6) (valT_20_16 7)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk7_ok_20_16 : checkBlockStep fullLow 20 16 7 (valT_20_16 7) (valT_20_16 8) = true :=
  blkOf (checkRowStep fullLow 16 7 20 (valT_20_16 7) (valT_20_16 8)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk8_ok_20_16 : checkBlockStep fullLow 20 16 8 (valT_20_16 8) (valT_20_16 9) = true :=
  blkOf (checkRowStep fullLow 16 8 20 (valT_20_16 8) (valT_20_16 9)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk9_ok_20_16 : checkBlockStep fullLow 20 16 9 (valT_20_16 9) (valT_20_16 10) = true :=
  blkOf (checkRowStep fullLow 16 9 20 (valT_20_16 9) (valT_20_16 10)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk10_ok_20_16 : checkBlockStep fullLow 20 16 10 (valT_20_16 10) (valT_20_16 11) = true :=
  blkOf (checkRowStep fullLow 16 10 20 (valT_20_16 10) (valT_20_16 11)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk_all_ok_20_16 (b : ℕ) (hb : b < 11) : checkBlockStep fullLow 20 16 b (valT_20_16 b) (valT_20_16 (b + 1)) = true :=
  all11 blk0_ok_20_16 blk1_ok_20_16 blk2_ok_20_16 blk3_ok_20_16 blk4_ok_20_16 blk5_ok_20_16 blk6_ok_20_16 blk7_ok_20_16 blk8_ok_20_16 blk9_ok_20_16 blk10_ok_20_16 b hb

theorem root_ok_20_16 :
    ((List.range (20 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_20_16 0 k') (Cell20_16.scalar0_20_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_20_16 :
    checkCellRadii fullLow 20 16 valT_20_16 Cell20_16.rad20_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(20, 16)`. -/
theorem cellScalar_ok_20_16 :
    checkCellScalar fullLow 20 16 valT_20_16 Cell20_16.scalar0_20_16 Cell20_16.rad20_16 = true :=
  cellScalar_of_parts seed_ok_20_16 blk_all_ok_20_16 root_ok_20_16 rad_ok_20_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell20_16.rad20_16` for Product cell `(20, 16)`. -/
theorem fullRadius_20_16 {b : ℕ} (hb : b < 11)
    (s : Fin 20 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_20_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell20_16.rad20_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 20 ≤ 28)
    cellScalar_ok_20_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(20, 16)` (`k = 0`, `i = 19`). -/
theorem scalarRootBound_20_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 20 => nuLawProd (0 : Fin 3) 20 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 20)
      Cell20_16.L20_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 20 ≤ 28) Cell20_16.V20_16 fullLow_template_le
    (cellScalar_ok_20_16 :
      checkCellScalar fullLow 20 (Event.width (0 : Fin 3))
        valT_20_16 Cell20_16.scalar0_20_16 Cell20_16.rad20_16 = true)

end

end Uniform2754.ChainDetailed.Product
