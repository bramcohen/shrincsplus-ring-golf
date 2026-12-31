import Uniform2752FinalPProductCellsAll
import Uniform2752FinalPProductScalarCellsA
import Uniform2752FinalPProductScalarCellsB
import Uniform2752FinalPProductScalarCellsC
import Uniform2752FinalPProductScalarCellsD
import Uniform2752FinalPProductScalarCellsE

/-!
Statement and proofs; built by the lead before landing.

Statement first. Unified 40-cell scalar continuation dispatch module discharging
`ScalarRootBound` across all 37 `q ≥ 9` Product cells and full-degree `Spill.Radius`
(`cut = 28`) across all 40 Product cells:
* `productValT` and `productRad`: uniform 40-cell selectors for `valT_<q>_<u>` and `rad<q>_<u>`;
* `productCellScalar_ok`: `checkCellScalar fullLow (i.val + 1) (Event.width k) ... = true`
  for all `(k, i) ∉ alignedCells`;
* `productFullRadius`: full-degree `Spill.Radius (Event.width k) b s (111 / 100) ... 28`
  against `productRad k i` for all 40 Product cells (used by the first-discard payment `J_j`);
* `productScalarRootBound`: `CellCommon.ScalarRootBound` for all Product cells with `9 ≤ i.val + 1`;
* `productCellTableV2` (status (a), ZERO open inputs!) and `productCellDataCV2`
  (leaving ONLY `(M, rootCost)` open on `CellDataC`).
Namespace `Uniform2754.ChainDetailed.Product`.
Status of pieces: all theorems and `productCellTableV2` are status (a) (zero open inputs);
`productCellDataCV2` takes only `(M, rootCost)`.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open scoped Classical BigOperators
noncomputable section

/-- Backward scalar continuation table `valT` for each of the 40 Product cells. -/
def productValT (k : Fin 3) (i : Fin 28) : ℕ → ℕ → ℕ :=
  match k.val, i.val with
  | 0, 5 => valT_6_16
  | 0, 6 => valT_7_16
  | 0, 7 => valT_8_16
  | 0, 8 => valT_9_16
  | 0, 9 => valT_10_16
  | 0, 10 => valT_11_16
  | 0, 11 => valT_12_16
  | 0, 12 => valT_13_16
  | 0, 13 => valT_14_16
  | 0, 14 => valT_15_16
  | 0, 15 => valT_16_16
  | 0, 16 => valT_17_16
  | 0, 17 => valT_18_16
  | 0, 18 => valT_19_16
  | 0, 19 => valT_20_16
  | 0, 20 => valT_21_16
  | 0, 21 => valT_22_16
  | 0, 22 => valT_23_16
  | 0, 23 => valT_24_16
  | 0, 24 => valT_25_16
  | 0, 25 => valT_26_16
  | 0, 26 => valT_27_16
  | 1, 8 => valT_9_32
  | 1, 9 => valT_10_32
  | 1, 10 => valT_11_32
  | 1, 11 => valT_12_32
  | 1, 12 => valT_13_32
  | 1, 13 => valT_14_32
  | 1, 14 => valT_15_32
  | 1, 15 => valT_16_32
  | 1, 16 => valT_17_32
  | 1, 17 => valT_18_32
  | 1, 18 => valT_19_32
  | 1, 19 => valT_20_32
  | 1, 20 => valT_21_32
  | 1, 21 => valT_22_32
  | 1, 22 => valT_23_32
  | 1, 23 => valT_24_32
  | 1, 24 => valT_25_32
  | 1, 25 => valT_26_32
  | _, _ => fun _ _ => 0

/-- Escape-radius table `rad` for each of the 40 Product cells. -/
def productRad (k : Fin 3) (i : Fin 28) : ℕ → ℕ → ℕ → ℕ :=
  match k.val, i.val with
  | 0, 5 => Cell6_16.rad6_16
  | 0, 6 => Cell7_16.rad7_16
  | 0, 7 => Cell8_16.rad8_16
  | 0, 8 => Cell9_16.rad9_16
  | 0, 9 => Cell10_16.rad10_16
  | 0, 10 => Cell11_16.rad11_16
  | 0, 11 => Cell12_16.rad12_16
  | 0, 12 => Cell13_16.rad13_16
  | 0, 13 => Cell14_16.rad14_16
  | 0, 14 => Cell15_16.rad15_16
  | 0, 15 => Cell16_16.rad16_16
  | 0, 16 => Cell17_16.rad17_16
  | 0, 17 => Cell18_16.rad18_16
  | 0, 18 => Cell19_16.rad19_16
  | 0, 19 => Cell20_16.rad20_16
  | 0, 20 => Cell21_16.rad21_16
  | 0, 21 => Cell22_16.rad22_16
  | 0, 22 => Cell23_16.rad23_16
  | 0, 23 => Cell24_16.rad24_16
  | 0, 24 => Cell25_16.rad25_16
  | 0, 25 => Cell26_16.rad26_16
  | 0, 26 => Cell27_16.rad27_16
  | 1, 8 => Cell9_32.rad9_32
  | 1, 9 => Cell10_32.rad10_32
  | 1, 10 => Cell11_32.rad11_32
  | 1, 11 => Cell12_32.rad12_32
  | 1, 12 => Cell13_32.rad13_32
  | 1, 13 => Cell14_32.rad14_32
  | 1, 14 => Cell15_32.rad15_32
  | 1, 15 => Cell16_32.rad16_32
  | 1, 16 => Cell17_32.rad17_32
  | 1, 17 => Cell18_32.rad18_32
  | 1, 18 => Cell19_32.rad19_32
  | 1, 19 => Cell20_32.rad20_32
  | 1, 20 => Cell21_32.rad21_32
  | 1, 21 => Cell22_32.rad22_32
  | 1, 22 => Cell23_32.rad23_32
  | 1, 23 => Cell24_32.rad24_32
  | 1, 24 => Cell25_32.rad25_32
  | 1, 25 => Cell26_32.rad26_32
  | _, _ => fun _ _ _ => 0

/-- `checkCellScalar = true` uniformly across all 40 Product cells. -/
theorem productCellScalar_ok (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells) :
    checkCellScalar fullLow (i.val + 1) (Event.width k)
      (productValT k i) (productScalar0 k i) (productRad k i) = true := by
  have hp : isProductCell k i := (not_mem_alignedCells_iff k i).mp h
  rcases k with ⟨kv, hkv⟩
  rcases i with ⟨iv, hiv⟩
  rcases kv with _ | _ | _ | kv
  · rcases iv with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | iv
    · exfalso; change (0 = 0 ∧ 5 ≤ 0 ∧ 0 ≤ 26) ∨ (0 = 1 ∧ 8 ≤ 0 ∧ 0 ≤ 25) at hp; omega
    · exfalso; change (0 = 0 ∧ 5 ≤ 1 ∧ 1 ≤ 26) ∨ (0 = 1 ∧ 8 ≤ 1 ∧ 1 ≤ 25) at hp; omega
    · exfalso; change (0 = 0 ∧ 5 ≤ 2 ∧ 2 ≤ 26) ∨ (0 = 1 ∧ 8 ≤ 2 ∧ 2 ≤ 25) at hp; omega
    · exfalso; change (0 = 0 ∧ 5 ≤ 3 ∧ 3 ≤ 26) ∨ (0 = 1 ∧ 8 ≤ 3 ∧ 3 ≤ 25) at hp; omega
    · exfalso; change (0 = 0 ∧ 5 ≤ 4 ∧ 4 ≤ 26) ∨ (0 = 1 ∧ 8 ≤ 4 ∧ 4 ≤ 25) at hp; omega
    · exact cellScalar_ok_6_16
    · exact cellScalar_ok_7_16
    · exact cellScalar_ok_8_16
    · exact cellScalar_ok_9_16
    · exact cellScalar_ok_10_16
    · exact cellScalar_ok_11_16
    · exact cellScalar_ok_12_16
    · exact cellScalar_ok_13_16
    · exact cellScalar_ok_14_16
    · exact cellScalar_ok_15_16
    · exact cellScalar_ok_16_16
    · exact cellScalar_ok_17_16
    · exact cellScalar_ok_18_16
    · exact cellScalar_ok_19_16
    · exact cellScalar_ok_20_16
    · exact cellScalar_ok_21_16
    · exact cellScalar_ok_22_16
    · exact cellScalar_ok_23_16
    · exact cellScalar_ok_24_16
    · exact cellScalar_ok_25_16
    · exact cellScalar_ok_26_16
    · exact cellScalar_ok_27_16
    · exfalso; change (0 = 0 ∧ 5 ≤ 27 ∧ 27 ≤ 26) ∨ (0 = 1 ∧ 8 ≤ 27 ∧ 27 ≤ 25) at hp; omega
    · exfalso; omega
  · rcases iv with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | iv
    · exfalso; change (1 = 0 ∧ 5 ≤ 0 ∧ 0 ≤ 26) ∨ (1 = 1 ∧ 8 ≤ 0 ∧ 0 ≤ 25) at hp; omega
    · exfalso; change (1 = 0 ∧ 5 ≤ 1 ∧ 1 ≤ 26) ∨ (1 = 1 ∧ 8 ≤ 1 ∧ 1 ≤ 25) at hp; omega
    · exfalso; change (1 = 0 ∧ 5 ≤ 2 ∧ 2 ≤ 26) ∨ (1 = 1 ∧ 8 ≤ 2 ∧ 2 ≤ 25) at hp; omega
    · exfalso; change (1 = 0 ∧ 5 ≤ 3 ∧ 3 ≤ 26) ∨ (1 = 1 ∧ 8 ≤ 3 ∧ 3 ≤ 25) at hp; omega
    · exfalso; change (1 = 0 ∧ 5 ≤ 4 ∧ 4 ≤ 26) ∨ (1 = 1 ∧ 8 ≤ 4 ∧ 4 ≤ 25) at hp; omega
    · exfalso; change (1 = 0 ∧ 5 ≤ 5 ∧ 5 ≤ 26) ∨ (1 = 1 ∧ 8 ≤ 5 ∧ 5 ≤ 25) at hp; omega
    · exfalso; change (1 = 0 ∧ 5 ≤ 6 ∧ 6 ≤ 26) ∨ (1 = 1 ∧ 8 ≤ 6 ∧ 6 ≤ 25) at hp; omega
    · exfalso; change (1 = 0 ∧ 5 ≤ 7 ∧ 7 ≤ 26) ∨ (1 = 1 ∧ 8 ≤ 7 ∧ 7 ≤ 25) at hp; omega
    · exact cellScalar_ok_9_32
    · exact cellScalar_ok_10_32
    · exact cellScalar_ok_11_32
    · exact cellScalar_ok_12_32
    · exact cellScalar_ok_13_32
    · exact cellScalar_ok_14_32
    · exact cellScalar_ok_15_32
    · exact cellScalar_ok_16_32
    · exact cellScalar_ok_17_32
    · exact cellScalar_ok_18_32
    · exact cellScalar_ok_19_32
    · exact cellScalar_ok_20_32
    · exact cellScalar_ok_21_32
    · exact cellScalar_ok_22_32
    · exact cellScalar_ok_23_32
    · exact cellScalar_ok_24_32
    · exact cellScalar_ok_25_32
    · exact cellScalar_ok_26_32
    · exfalso; change (1 = 0 ∧ 5 ≤ 26 ∧ 26 ≤ 26) ∨ (1 = 1 ∧ 8 ≤ 26 ∧ 26 ≤ 25) at hp; omega
    · exfalso; change (1 = 0 ∧ 5 ≤ 27 ∧ 27 ≤ 26) ∨ (1 = 1 ∧ 8 ≤ 27 ∧ 27 ≤ 25) at hp; omega
    · exfalso; omega
  · exfalso; change (2 = 0 ∧ 5 ≤ iv ∧ iv ≤ 26) ∨ (2 = 1 ∧ 8 ≤ iv ∧ iv ≤ 25) at hp; omega
  · exfalso; omega

/-- Full-degree `Spill.Radius` (`cut = 28`) against `productRad k i` across all 40 Product cells. -/
theorem productFullRadius (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells)
    {b : ℕ} (hb : b < 11)
    (s : Fin (i.val + 1) → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius (Event.width k) b s (111 / 100)
      (fun idx => (productValT k i (b + 1) idx : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (productRad k i b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 := by
  have hbounds := isProductCell_bounds ((not_mem_alignedCells_iff k i).mp h)
  have hq28 : i.val + 1 ≤ 28 := by omega
  exact fullRadius_of_cellScalar fullLow_template_le hq28
    (productCellScalar_ok k i h) hb s hk8

/-- Status-(a) `ScalarRootBound` across all Product cells with `9 ≤ i.val + 1` (zero open inputs). -/
theorem productScalarRootBound (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells)
    (_h9 : 9 ≤ i.val + 1) :
    CellCommon.ScalarRootBound k
      (fun j => nuLawProd k (i.val + 1) (j.val + 1))
      (fun _ => Reentry.ZProd k (i.val + 1))
      (productL k i) := by
  have hbounds := isProductCell_bounds ((not_mem_alignedCells_iff k i).mp h)
  have hq28 : i.val + 1 ≤ 28 := by omega
  exact scalarRootBound_of_cellScalar hbounds.1 hq28 (productPage k i)
    fullLow_template_le (productCellScalar_ok k i h)

/-- Unconditional status-(a) `Reentry.CellTableCV2 k i` across all 40 Product cells
    (ZERO open hypotheses: `nuLawProd`, `ZProd_nonneg`, and `productScalarRootBound` all discharged). -/
def productCellTableV2 (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells) :
    Reentry.CellTableCV2 k i :=
  productCellTableV2Prod k i h (productScalarRootBound k i h)

/-- Assembly of `Reentry.CellDataC k i` across all 40 Product cells with `hZ`, `hfeeAt`,
    and `ScalarRootBound` already discharged, leaving only `(M, rootCost)`. -/
def productCellDataCV2 (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells)
    (M : Model (i.val + 1) (roundOffers (productExactOffers k i))
      (productGuard k i) (CstPhysV2 k (i.val + 1) (productExactOffers k i)))
    (rootCost : ∀ j : Fin (i.val + 1), j.val < 8 → ∀ r, r ≤ 48 →
      Reentry.fee1 (nuLawProd k (i.val + 1) (j.val + 1))
        (Reentry.ZProd k (i.val + 1)) (Reentry.Th (CellCommon.t16Of k) r) ≤
        Load.unitCap k * (CellCommon.scRoot (Event.width k) (i.val + 1) j *
          CstPhysV2 k (i.val + 1) (productExactOffers k i) 0 (CellCommon.rsRoot j) r)) :
    Reentry.CellDataC k i :=
  productCellDataCProd k i h (productScalarRootBound k i h) M rootCost

#print axioms productCellScalar_ok
#print axioms productFullRadius
#print axioms productScalarRootBound
#print axioms productCellTableV2
#print axioms productCellDataCV2
end
end Uniform2754.ChainDetailed.Product

-- W20 scalar measurement v1 ScalarAllV2
