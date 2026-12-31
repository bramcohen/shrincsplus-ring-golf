import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductScalarPiece9_32
import Uniform2752FinalPProductScalarPiece12_16
import Uniform2752FinalPProductScalarPiece14_32
import Uniform2752FinalPProductScalarPiece17_16
import Uniform2752FinalPProductScalarPiece19_32
import Uniform2752FinalPProductScalarPiece22_16
import Uniform2752FinalPProductScalarPiece24_32
import Uniform2752FinalPProductScalarPiece27_16

-- W20 scalar measurement v1 ScalarCellsE
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell9_32.rad9_32` for Product cell `(9, 32)`. -/
theorem fullRadius_9_32 {b : ℕ} (hb : b < 11)
    (s : Fin 9 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_9_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell9_32.rad9_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 9 ≤ 28)
    cellScalar_ok_9_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(9, 32)` (`k = 1`, `i = 8`). -/
theorem scalarRootBound_9_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 9 => nuLawProd (1 : Fin 3) 9 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 9)
      Cell9_32.L9_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 9 ≤ 28) Cell9_32.V9_32 fullLow_template_le
    (cellScalar_ok_9_32 :
      checkCellScalar fullLow 9 (Event.width (1 : Fin 3))
        valT_9_32 Cell9_32.scalar0_9_32 Cell9_32.rad9_32 = true)

#print axioms cellScalar_ok_9_32
#print axioms fullRadius_9_32
#print axioms scalarRootBound_9_32
end

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell12_16.rad12_16` for Product cell `(12, 16)`. -/
theorem fullRadius_12_16 {b : ℕ} (hb : b < 11)
    (s : Fin 12 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_12_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell12_16.rad12_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 12 ≤ 28)
    cellScalar_ok_12_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(12, 16)` (`k = 0`, `i = 11`). -/
theorem scalarRootBound_12_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 12 => nuLawProd (0 : Fin 3) 12 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 12)
      Cell12_16.L12_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 12 ≤ 28) Cell12_16.V12_16 fullLow_template_le
    (cellScalar_ok_12_16 :
      checkCellScalar fullLow 12 (Event.width (0 : Fin 3))
        valT_12_16 Cell12_16.scalar0_12_16 Cell12_16.rad12_16 = true)

#print axioms cellScalar_ok_12_16
#print axioms fullRadius_12_16
#print axioms scalarRootBound_12_16
end

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell14_32.rad14_32` for Product cell `(14, 32)`. -/
theorem fullRadius_14_32 {b : ℕ} (hb : b < 11)
    (s : Fin 14 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_14_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell14_32.rad14_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 14 ≤ 28)
    cellScalar_ok_14_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(14, 32)` (`k = 1`, `i = 13`). -/
theorem scalarRootBound_14_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 14 => nuLawProd (1 : Fin 3) 14 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 14)
      Cell14_32.L14_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 14 ≤ 28) Cell14_32.V14_32 fullLow_template_le
    (cellScalar_ok_14_32 :
      checkCellScalar fullLow 14 (Event.width (1 : Fin 3))
        valT_14_32 Cell14_32.scalar0_14_32 Cell14_32.rad14_32 = true)

#print axioms cellScalar_ok_14_32
#print axioms fullRadius_14_32
#print axioms scalarRootBound_14_32
end

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell17_16.rad17_16` for Product cell `(17, 16)`. -/
theorem fullRadius_17_16 {b : ℕ} (hb : b < 11)
    (s : Fin 17 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_17_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell17_16.rad17_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 17 ≤ 28)
    cellScalar_ok_17_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(17, 16)` (`k = 0`, `i = 16`). -/
theorem scalarRootBound_17_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 17 => nuLawProd (0 : Fin 3) 17 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 17)
      Cell17_16.L17_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 17 ≤ 28) Cell17_16.V17_16 fullLow_template_le
    (cellScalar_ok_17_16 :
      checkCellScalar fullLow 17 (Event.width (0 : Fin 3))
        valT_17_16 Cell17_16.scalar0_17_16 Cell17_16.rad17_16 = true)

#print axioms cellScalar_ok_17_16
#print axioms fullRadius_17_16
#print axioms scalarRootBound_17_16
end

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell19_32.rad19_32` for Product cell `(19, 32)`. -/
theorem fullRadius_19_32 {b : ℕ} (hb : b < 11)
    (s : Fin 19 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_19_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell19_32.rad19_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 19 ≤ 28)
    cellScalar_ok_19_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(19, 32)` (`k = 1`, `i = 18`). -/
theorem scalarRootBound_19_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 19 => nuLawProd (1 : Fin 3) 19 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 19)
      Cell19_32.L19_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 19 ≤ 28) Cell19_32.V19_32 fullLow_template_le
    (cellScalar_ok_19_32 :
      checkCellScalar fullLow 19 (Event.width (1 : Fin 3))
        valT_19_32 Cell19_32.scalar0_19_32 Cell19_32.rad19_32 = true)

#print axioms cellScalar_ok_19_32
#print axioms fullRadius_19_32
#print axioms scalarRootBound_19_32
end

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell22_16.rad22_16` for Product cell `(22, 16)`. -/
theorem fullRadius_22_16 {b : ℕ} (hb : b < 11)
    (s : Fin 22 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_22_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell22_16.rad22_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 22 ≤ 28)
    cellScalar_ok_22_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(22, 16)` (`k = 0`, `i = 21`). -/
theorem scalarRootBound_22_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 22 => nuLawProd (0 : Fin 3) 22 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 22)
      Cell22_16.L22_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 22 ≤ 28) Cell22_16.V22_16 fullLow_template_le
    (cellScalar_ok_22_16 :
      checkCellScalar fullLow 22 (Event.width (0 : Fin 3))
        valT_22_16 Cell22_16.scalar0_22_16 Cell22_16.rad22_16 = true)

#print axioms cellScalar_ok_22_16
#print axioms fullRadius_22_16
#print axioms scalarRootBound_22_16
end

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell24_32.rad24_32` for Product cell `(24, 32)`. -/
theorem fullRadius_24_32 {b : ℕ} (hb : b < 11)
    (s : Fin 24 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_24_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell24_32.rad24_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 24 ≤ 28)
    cellScalar_ok_24_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(24, 32)` (`k = 1`, `i = 23`). -/
theorem scalarRootBound_24_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 24 => nuLawProd (1 : Fin 3) 24 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 24)
      Cell24_32.L24_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 24 ≤ 28) Cell24_32.V24_32 fullLow_template_le
    (cellScalar_ok_24_32 :
      checkCellScalar fullLow 24 (Event.width (1 : Fin 3))
        valT_24_32 Cell24_32.scalar0_24_32 Cell24_32.rad24_32 = true)

#print axioms cellScalar_ok_24_32
#print axioms fullRadius_24_32
#print axioms scalarRootBound_24_32
end

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell27_16.rad27_16` for Product cell `(27, 16)`. -/
theorem fullRadius_27_16 {b : ℕ} (hb : b < 11)
    (s : Fin 27 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_27_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell27_16.rad27_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 27 ≤ 28)
    cellScalar_ok_27_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(27, 16)` (`k = 0`, `i = 26`). -/
theorem scalarRootBound_27_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 27 => nuLawProd (0 : Fin 3) 27 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 27)
      Cell27_16.L27_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 27 ≤ 28) Cell27_16.V27_16 fullLow_template_le
    (cellScalar_ok_27_16 :
      checkCellScalar fullLow 27 (Event.width (0 : Fin 3))
        valT_27_16 Cell27_16.scalar0_27_16 Cell27_16.rad27_16 = true)

#print axioms cellScalar_ok_27_16
#print axioms fullRadius_27_16
#print axioms scalarRootBound_27_16
end

end Uniform2754.ChainDetailed.Product
