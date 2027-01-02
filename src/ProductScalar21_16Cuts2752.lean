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

theorem blk0_ok_21_16 : checkBlockStep fullLow 21 16 0 (valT_21_16 0) (valT_21_16 1) = true :=
  blkOf (checkRowStep fullLow 16 0 21 (valT_21_16 0) (valT_21_16 1)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk1_ok_21_16 : checkBlockStep fullLow 21 16 1 (valT_21_16 1) (valT_21_16 2) = true :=
  blkOf (checkRowStep fullLow 16 1 21 (valT_21_16 1) (valT_21_16 2)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk2_ok_21_16 : checkBlockStep fullLow 21 16 2 (valT_21_16 2) (valT_21_16 3) = true :=
  blkOf (checkRowStep fullLow 16 2 21 (valT_21_16 2) (valT_21_16 3)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk3_ok_21_16 : checkBlockStep fullLow 21 16 3 (valT_21_16 3) (valT_21_16 4) = true :=
  blkOf (checkRowStep fullLow 16 3 21 (valT_21_16 3) (valT_21_16 4)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk4_ok_21_16 : checkBlockStep fullLow 21 16 4 (valT_21_16 4) (valT_21_16 5) = true :=
  blkOf (checkRowStep fullLow 16 4 21 (valT_21_16 4) (valT_21_16 5)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk5_ok_21_16 : checkBlockStep fullLow 21 16 5 (valT_21_16 5) (valT_21_16 6) = true :=
  blkOf (checkRowStep fullLow 16 5 21 (valT_21_16 5) (valT_21_16 6)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk6_ok_21_16 : checkBlockStep fullLow 21 16 6 (valT_21_16 6) (valT_21_16 7) = true :=
  blkOf (checkRowStep fullLow 16 6 21 (valT_21_16 6) (valT_21_16 7)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk7_ok_21_16 : checkBlockStep fullLow 21 16 7 (valT_21_16 7) (valT_21_16 8) = true :=
  blkOf (checkRowStep fullLow 16 7 21 (valT_21_16 7) (valT_21_16 8)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk8_ok_21_16 : checkBlockStep fullLow 21 16 8 (valT_21_16 8) (valT_21_16 9) = true :=
  blkOf (checkRowStep fullLow 16 8 21 (valT_21_16 8) (valT_21_16 9)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk9_ok_21_16 : checkBlockStep fullLow 21 16 9 (valT_21_16 9) (valT_21_16 10) = true :=
  blkOf (checkRowStep fullLow 16 9 21 (valT_21_16 9) (valT_21_16 10)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk10_ok_21_16 : checkBlockStep fullLow 21 16 10 (valT_21_16 10) (valT_21_16 11) = true :=
  blkOf (checkRowStep fullLow 16 10 21 (valT_21_16 10) (valT_21_16 11)) [2,5,9,15,22] ⟨cr,cr,cr,cr,cr,trivial⟩

theorem blk_all_ok_21_16 (b : ℕ) (hb : b < 11) : checkBlockStep fullLow 21 16 b (valT_21_16 b) (valT_21_16 (b + 1)) = true :=
  all11 blk0_ok_21_16 blk1_ok_21_16 blk2_ok_21_16 blk3_ok_21_16 blk4_ok_21_16 blk5_ok_21_16 blk6_ok_21_16 blk7_ok_21_16 blk8_ok_21_16 blk9_ok_21_16 blk10_ok_21_16 b hb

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

end Uniform2754.ChainDetailed.Product
