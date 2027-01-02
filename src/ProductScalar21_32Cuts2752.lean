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

theorem blk0_ok_21_32 : checkBlockStep fullLow 21 32 0 (valT_21_32 0) (valT_21_32 1) = true :=
  blkOf (checkRowStep fullLow 32 0 21 (valT_21_32 0) (valT_21_32 1)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk1_ok_21_32 : checkBlockStep fullLow 21 32 1 (valT_21_32 1) (valT_21_32 2) = true :=
  blkOf (checkRowStep fullLow 32 1 21 (valT_21_32 1) (valT_21_32 2)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk2_ok_21_32 : checkBlockStep fullLow 21 32 2 (valT_21_32 2) (valT_21_32 3) = true :=
  blkOf (checkRowStep fullLow 32 2 21 (valT_21_32 2) (valT_21_32 3)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk3_ok_21_32 : checkBlockStep fullLow 21 32 3 (valT_21_32 3) (valT_21_32 4) = true :=
  blkOf (checkRowStep fullLow 32 3 21 (valT_21_32 3) (valT_21_32 4)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk4_ok_21_32 : checkBlockStep fullLow 21 32 4 (valT_21_32 4) (valT_21_32 5) = true :=
  blkOf (checkRowStep fullLow 32 4 21 (valT_21_32 4) (valT_21_32 5)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk5_ok_21_32 : checkBlockStep fullLow 21 32 5 (valT_21_32 5) (valT_21_32 6) = true :=
  blkOf (checkRowStep fullLow 32 5 21 (valT_21_32 5) (valT_21_32 6)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk6_ok_21_32 : checkBlockStep fullLow 21 32 6 (valT_21_32 6) (valT_21_32 7) = true :=
  blkOf (checkRowStep fullLow 32 6 21 (valT_21_32 6) (valT_21_32 7)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk7_ok_21_32 : checkBlockStep fullLow 21 32 7 (valT_21_32 7) (valT_21_32 8) = true :=
  blkOf (checkRowStep fullLow 32 7 21 (valT_21_32 7) (valT_21_32 8)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk8_ok_21_32 : checkBlockStep fullLow 21 32 8 (valT_21_32 8) (valT_21_32 9) = true :=
  blkOf (checkRowStep fullLow 32 8 21 (valT_21_32 8) (valT_21_32 9)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk9_ok_21_32 : checkBlockStep fullLow 21 32 9 (valT_21_32 9) (valT_21_32 10) = true :=
  blkOf (checkRowStep fullLow 32 9 21 (valT_21_32 9) (valT_21_32 10)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk10_ok_21_32 : checkBlockStep fullLow 21 32 10 (valT_21_32 10) (valT_21_32 11) = true :=
  blkOf (checkRowStep fullLow 32 10 21 (valT_21_32 10) (valT_21_32 11)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk_all_ok_21_32 (b : ℕ) (hb : b < 11) : checkBlockStep fullLow 21 32 b (valT_21_32 b) (valT_21_32 (b + 1)) = true :=
  all11 blk0_ok_21_32 blk1_ok_21_32 blk2_ok_21_32 blk3_ok_21_32 blk4_ok_21_32 blk5_ok_21_32 blk6_ok_21_32 blk7_ok_21_32 blk8_ok_21_32 blk9_ok_21_32 blk10_ok_21_32 b hb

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

end Uniform2754.ChainDetailed.Product
