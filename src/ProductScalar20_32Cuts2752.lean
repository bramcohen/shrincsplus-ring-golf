import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell20_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `20_32`. -/
abbrev valT_20_32 : ℕ → ℕ → ℕ := Cell20_32.valT_20_32

theorem seed_ok_20_32 :
    ((List.range (20 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (20 - k')) (valT_20_32 11 k')) = true := by
  decide +kernel

theorem blk0_ok_20_32 : checkBlockStep fullLow 20 32 0 (valT_20_32 0) (valT_20_32 1) = true :=
  blkOf (checkRowStep fullLow 32 0 20 (valT_20_32 0) (valT_20_32 1)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk1_ok_20_32 : checkBlockStep fullLow 20 32 1 (valT_20_32 1) (valT_20_32 2) = true :=
  blkOf (checkRowStep fullLow 32 1 20 (valT_20_32 1) (valT_20_32 2)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk2_ok_20_32 : checkBlockStep fullLow 20 32 2 (valT_20_32 2) (valT_20_32 3) = true :=
  blkOf (checkRowStep fullLow 32 2 20 (valT_20_32 2) (valT_20_32 3)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk3_ok_20_32 : checkBlockStep fullLow 20 32 3 (valT_20_32 3) (valT_20_32 4) = true :=
  blkOf (checkRowStep fullLow 32 3 20 (valT_20_32 3) (valT_20_32 4)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk4_ok_20_32 : checkBlockStep fullLow 20 32 4 (valT_20_32 4) (valT_20_32 5) = true :=
  blkOf (checkRowStep fullLow 32 4 20 (valT_20_32 4) (valT_20_32 5)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk5_ok_20_32 : checkBlockStep fullLow 20 32 5 (valT_20_32 5) (valT_20_32 6) = true :=
  blkOf (checkRowStep fullLow 32 5 20 (valT_20_32 5) (valT_20_32 6)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk6_ok_20_32 : checkBlockStep fullLow 20 32 6 (valT_20_32 6) (valT_20_32 7) = true :=
  blkOf (checkRowStep fullLow 32 6 20 (valT_20_32 6) (valT_20_32 7)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk7_ok_20_32 : checkBlockStep fullLow 20 32 7 (valT_20_32 7) (valT_20_32 8) = true :=
  blkOf (checkRowStep fullLow 32 7 20 (valT_20_32 7) (valT_20_32 8)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk8_ok_20_32 : checkBlockStep fullLow 20 32 8 (valT_20_32 8) (valT_20_32 9) = true :=
  blkOf (checkRowStep fullLow 32 8 20 (valT_20_32 8) (valT_20_32 9)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk9_ok_20_32 : checkBlockStep fullLow 20 32 9 (valT_20_32 9) (valT_20_32 10) = true :=
  blkOf (checkRowStep fullLow 32 9 20 (valT_20_32 9) (valT_20_32 10)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk10_ok_20_32 : checkBlockStep fullLow 20 32 10 (valT_20_32 10) (valT_20_32 11) = true :=
  blkOf (checkRowStep fullLow 32 10 20 (valT_20_32 10) (valT_20_32 11)) [2,5,9,15,21] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk_all_ok_20_32 (b : ℕ) (hb : b < 11) : checkBlockStep fullLow 20 32 b (valT_20_32 b) (valT_20_32 (b + 1)) = true :=
  all11 blk0_ok_20_32 blk1_ok_20_32 blk2_ok_20_32 blk3_ok_20_32 blk4_ok_20_32 blk5_ok_20_32 blk6_ok_20_32 blk7_ok_20_32 blk8_ok_20_32 blk9_ok_20_32 blk10_ok_20_32 b hb

theorem root_ok_20_32 :
    ((List.range (20 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_20_32 0 k') (Cell20_32.scalar0_20_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_20_32 :
    checkCellRadii fullLow 20 32 valT_20_32 Cell20_32.rad20_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(20, 32)`. -/
theorem cellScalar_ok_20_32 :
    checkCellScalar fullLow 20 32 valT_20_32 Cell20_32.scalar0_20_32 Cell20_32.rad20_32 = true :=
  cellScalar_of_parts seed_ok_20_32 blk_all_ok_20_32 root_ok_20_32 rad_ok_20_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell20_32.rad20_32` for Product cell `(20, 32)`. -/
theorem fullRadius_20_32 {b : ℕ} (hb : b < 11)
    (s : Fin 20 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_20_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell20_32.rad20_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 20 ≤ 28)
    cellScalar_ok_20_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(20, 32)` (`k = 1`, `i = 19`). -/
theorem scalarRootBound_20_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 20 => nuLawProd (1 : Fin 3) 20 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 20)
      Cell20_32.L20_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 20 ≤ 28) Cell20_32.V20_32 fullLow_template_le
    (cellScalar_ok_20_32 :
      checkCellScalar fullLow 20 (Event.width (1 : Fin 3))
        valT_20_32 Cell20_32.scalar0_20_32 Cell20_32.rad20_32 = true)

end

end Uniform2754.ChainDetailed.Product
