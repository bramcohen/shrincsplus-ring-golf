import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductScalarPiece8_16
import Uniform2752FinalPProductScalarPiece11_16
import Uniform2752FinalPProductScalarPiece13_32
import Uniform2752FinalPProductScalarPiece16_16
import Uniform2752FinalPProductScalarPiece18_32
import Uniform2752FinalPProductScalarPiece21_16
import Uniform2752FinalPProductScalarPiece23_32
import Uniform2752FinalPProductScalarPiece26_16

-- W20 scalar measurement v1 ScalarCellsC
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell8_16.rad8_16` for Product cell `(8, 16)`. -/
theorem fullRadius_8_16 {b : ℕ} (hb : b < 11)
    (s : Fin 8 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_8_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell8_16.rad8_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 8 ≤ 28)
    cellScalar_ok_8_16 hb s hk8

#print axioms cellScalar_ok_8_16
#print axioms fullRadius_8_16
end

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell11_16.rad11_16` for Product cell `(11, 16)`. -/
theorem fullRadius_11_16 {b : ℕ} (hb : b < 11)
    (s : Fin 11 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_11_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell11_16.rad11_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 11 ≤ 28)
    cellScalar_ok_11_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(11, 16)` (`k = 0`, `i = 10`). -/
theorem scalarRootBound_11_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 11 => nuLawProd (0 : Fin 3) 11 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 11)
      Cell11_16.L11_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 11 ≤ 28) Cell11_16.V11_16 fullLow_template_le
    (cellScalar_ok_11_16 :
      checkCellScalar fullLow 11 (Event.width (0 : Fin 3))
        valT_11_16 Cell11_16.scalar0_11_16 Cell11_16.rad11_16 = true)

#print axioms cellScalar_ok_11_16
#print axioms fullRadius_11_16
#print axioms scalarRootBound_11_16
end

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell13_32.rad13_32` for Product cell `(13, 32)`. -/
theorem fullRadius_13_32 {b : ℕ} (hb : b < 11)
    (s : Fin 13 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_13_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell13_32.rad13_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 13 ≤ 28)
    cellScalar_ok_13_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(13, 32)` (`k = 1`, `i = 12`). -/
theorem scalarRootBound_13_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 13 => nuLawProd (1 : Fin 3) 13 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 13)
      Cell13_32.L13_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 13 ≤ 28) Cell13_32.V13_32 fullLow_template_le
    (cellScalar_ok_13_32 :
      checkCellScalar fullLow 13 (Event.width (1 : Fin 3))
        valT_13_32 Cell13_32.scalar0_13_32 Cell13_32.rad13_32 = true)

#print axioms cellScalar_ok_13_32
#print axioms fullRadius_13_32
#print axioms scalarRootBound_13_32
end

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell16_16.rad16_16` for Product cell `(16, 16)`. -/
theorem fullRadius_16_16 {b : ℕ} (hb : b < 11)
    (s : Fin 16 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_16_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell16_16.rad16_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 16 ≤ 28)
    cellScalar_ok_16_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(16, 16)` (`k = 0`, `i = 15`). -/
theorem scalarRootBound_16_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 16 => nuLawProd (0 : Fin 3) 16 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 16)
      Cell16_16.L16_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 16 ≤ 28) Cell16_16.V16_16 fullLow_template_le
    (cellScalar_ok_16_16 :
      checkCellScalar fullLow 16 (Event.width (0 : Fin 3))
        valT_16_16 Cell16_16.scalar0_16_16 Cell16_16.rad16_16 = true)

#print axioms cellScalar_ok_16_16
#print axioms fullRadius_16_16
#print axioms scalarRootBound_16_16
end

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

#print axioms cellScalar_ok_18_32
#print axioms fullRadius_18_32
#print axioms scalarRootBound_18_32
end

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

#print axioms cellScalar_ok_21_16
#print axioms fullRadius_21_16
#print axioms scalarRootBound_21_16
end

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell23_32.rad23_32` for Product cell `(23, 32)`. -/
theorem fullRadius_23_32 {b : ℕ} (hb : b < 11)
    (s : Fin 23 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_23_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell23_32.rad23_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 23 ≤ 28)
    cellScalar_ok_23_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(23, 32)` (`k = 1`, `i = 22`). -/
theorem scalarRootBound_23_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 23 => nuLawProd (1 : Fin 3) 23 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 23)
      Cell23_32.L23_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 23 ≤ 28) Cell23_32.V23_32 fullLow_template_le
    (cellScalar_ok_23_32 :
      checkCellScalar fullLow 23 (Event.width (1 : Fin 3))
        valT_23_32 Cell23_32.scalar0_23_32 Cell23_32.rad23_32 = true)

#print axioms cellScalar_ok_23_32
#print axioms fullRadius_23_32
#print axioms scalarRootBound_23_32
end

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell26_16.rad26_16` for Product cell `(26, 16)`. -/
theorem fullRadius_26_16 {b : ℕ} (hb : b < 11)
    (s : Fin 26 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_26_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell26_16.rad26_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 26 ≤ 28)
    cellScalar_ok_26_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(26, 16)` (`k = 0`, `i = 25`). -/
theorem scalarRootBound_26_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 26 => nuLawProd (0 : Fin 3) 26 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 26)
      Cell26_16.L26_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 26 ≤ 28) Cell26_16.V26_16 fullLow_template_le
    (cellScalar_ok_26_16 :
      checkCellScalar fullLow 26 (Event.width (0 : Fin 3))
        valT_26_16 Cell26_16.scalar0_26_16 Cell26_16.rad26_16 = true)

#print axioms cellScalar_ok_26_16
#print axioms fullRadius_26_16
#print axioms scalarRootBound_26_16
end

end Uniform2754.ChainDetailed.Product
