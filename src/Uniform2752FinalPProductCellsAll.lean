import Uniform2752FinalPProductAssemblyStoreC
import Uniform2752FinalPProductRootV2
import Uniform2752FinalPProductCell9_16Data
import Uniform2752FinalPProductCell10_16Data
import Uniform2752FinalPProductCell11_16Data
import Uniform2752FinalPProductCell12_16Data
import Uniform2752FinalPProductCell13_16Data
import Uniform2752FinalPProductCell14_16Data
import Uniform2752FinalPProductCell15_16Data
import Uniform2752FinalPProductCell16_16Data
import Uniform2752FinalPProductCell17_16Data
import Uniform2752FinalPProductCell18_16Data
import Uniform2752FinalPProductCell19_16Data
import Uniform2752FinalPProductCell20_16Data
import Uniform2752FinalPProductCell21_16Data
import Uniform2752FinalPProductCell22_16Data
import Uniform2752FinalPProductCell23_16Data
import Uniform2752FinalPProductCell24_16Data
import Uniform2752FinalPProductCell25_16Data
import Uniform2752FinalPProductCell26_16Data
import Uniform2752FinalPProductCell27_16Data
import Uniform2752FinalPProductCell12_32Data
import Uniform2752FinalPProductCell13_32Data
import Uniform2752FinalPProductCell14_32Data
import Uniform2752FinalPProductCell15_32Data
import Uniform2752FinalPProductCell16_32Data
import Uniform2752FinalPProductCell17_32Data
import Uniform2752FinalPProductCell18_32Data
import Uniform2752FinalPProductCell19_32Data
import Uniform2752FinalPProductCell20_32Data
import Uniform2752FinalPProductCell21_32Data
import Uniform2752FinalPProductCell22_32Data
import Uniform2752FinalPProductCell23_32Data
import Uniform2752FinalPProductCell24_32Data
import Uniform2752FinalPProductCell25_32Data

/-!
Statement and proofs; built by the lead before landing.

Statement first. 40-cell Product / 44-cell Aligned dispatch module assembling all 40
`Reentry.CellTableCV2 k i` instances:
* `isProductCell` and `alignedCells : Set (Fin 3 × Fin 28)` partitioning the `3 × 28 = 84`
  `(k, i)` cells into the 40 Product cells (`k = 0, q = 6..27` at `u = 16` and
  `k = 1, q = 9..26` at `u = 32`, where `q = i.val + 1`) and the 44 aligned cells;
* uniform selectors `productPage`, `productExactOffers`, `productGuard`, `productScalar0`,
  `productL`, together with `productOffersOK`, `productReceiptV2`, and `productGuard_nonneg`;
* polymorphic 40-cell `Reentry.CellTableCV2 k i` constructor `productCellTableV2Of` (whose
  data fields are uniform in `(k, i)` without `Eq.rec`), plus `ZProd_nonneg` and the
  `Uniform2752FinalPProductRootV2` specializations `productCellTableV2LawProd`,
  `productCellTableV2Prod`, and `productCellDataCProd` on
  `(Reentry.CProd k (i.val + 1), nuLawProd, Reentry.ZProd)` with `hfeeAt_prod` discharged;
* `productCellDataCOf` and `tables_of_product_cells_v2` connecting directly to
  `Uniform2754.ChainDetailed.tables_of_receipts_storeC alignedCells`.
Namespace `Uniform2754.ChainDetailed.Product`.
Status of pieces:
* definitions and proved properties (status (a)): all selectors, `not_mem_alignedCells_iff`,
  `productOffersOK`, `productReceiptV2`, `productGuard_nonneg`, `ZProd_nonneg`,
  `nuLawProd`, `hfeeAt_prod`, and the `CellTableCV2` / `CellDataC` / `tables_of_receipts_storeC`
  constructors;
* open inputs (status (c), OPEN): `ScalarRootBound` for `9 ≤ i.val + 1`, and `(M, rootCost)`
  at `productCellDataCProd`.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open scoped Classical BigOperators
noncomputable section

/-- Predicate selecting the 40 Product cells (`u = 16, q = 6..27` and `u = 32, q = 9..26`,
    where `u = Event.width k` and `q = i.val + 1`). -/
def isProductCell (k : Fin 3) (i : Fin 28) : Prop :=
  (k.val = 0 ∧ 8 ≤ i.val ∧ i.val ≤ 26) ∨
  (k.val = 1 ∧ 11 ≤ i.val ∧ i.val ≤ 24)

/-- Complement of `isProductCell`: the 44 cells handled by the aligned bounds in
    `tables_of_receipts_storeC`. -/
def alignedCells : Set (Fin 3 × Fin 28) :=
  { p | ¬ isProductCell p.1 p.2 }

theorem not_mem_alignedCells_iff (k : Fin 3) (i : Fin 28) :
    (k, i) ∉ alignedCells ↔ isProductCell k i := by
  unfold alignedCells
  change ¬ ¬ isProductCell k i ↔ isProductCell k i
  exact Classical.not_not

theorem isProductCell_bounds {k : Fin 3} {i : Fin 28} (h : isProductCell k i) :
    (k.val = 0 ∨ k.val = 1) ∧ 9 ≤ i.val + 1 ∧ i.val + 1 ≤ 27 := by
  unfold isProductCell at h
  omega

/-- Stored certificate page `V` for each of the 40 Product cells. -/
def productPage (k : Fin 3) (i : Fin 28) : ChainDetailed.Page :=
  match k.val, i.val with
  | 0, 8 => Cell9_16.V9_16
  | 0, 9 => Cell10_16.V10_16
  | 0, 10 => Cell11_16.V11_16
  | 0, 11 => Cell12_16.V12_16
  | 0, 12 => Cell13_16.V13_16
  | 0, 13 => Cell14_16.V14_16
  | 0, 14 => Cell15_16.V15_16
  | 0, 15 => Cell16_16.V16_16
  | 0, 16 => Cell17_16.V17_16
  | 0, 17 => Cell18_16.V18_16
  | 0, 18 => Cell19_16.V19_16
  | 0, 19 => Cell20_16.V20_16
  | 0, 20 => Cell21_16.V21_16
  | 0, 21 => Cell22_16.V22_16
  | 0, 22 => Cell23_16.V23_16
  | 0, 23 => Cell24_16.V24_16
  | 0, 24 => Cell25_16.V25_16
  | 0, 25 => Cell26_16.V26_16
  | 0, 26 => Cell27_16.V27_16
  | 1, 11 => Cell12_32.V12_32
  | 1, 12 => Cell13_32.V13_32
  | 1, 13 => Cell14_32.V14_32
  | 1, 14 => Cell15_32.V15_32
  | 1, 15 => Cell16_32.V16_32
  | 1, 16 => Cell17_32.V17_32
  | 1, 17 => Cell18_32.V18_32
  | 1, 18 => Cell19_32.V19_32
  | 1, 19 => Cell20_32.V20_32
  | 1, 20 => Cell21_32.V21_32
  | 1, 21 => Cell22_32.V22_32
  | 1, 22 => Cell23_32.V23_32
  | 1, 23 => Cell24_32.V24_32
  | 1, 24 => Cell25_32.V25_32
  | _, _ => fun _ _ _ => 0

/-- Unrounded rational offers `Oe` for each of the 40 Product cells. -/
def productExactOffers (k : Fin 3) (i : Fin 28) : ExactOffers :=
  match k.val, i.val with
  | 0, 8 => Cell9_16.Oe9_16
  | 0, 9 => Cell10_16.Oe10_16
  | 0, 10 => Cell11_16.Oe11_16
  | 0, 11 => Cell12_16.Oe12_16
  | 0, 12 => Cell13_16.Oe13_16
  | 0, 13 => Cell14_16.Oe14_16
  | 0, 14 => Cell15_16.Oe15_16
  | 0, 15 => Cell16_16.Oe16_16
  | 0, 16 => Cell17_16.Oe17_16
  | 0, 17 => Cell18_16.Oe18_16
  | 0, 18 => Cell19_16.Oe19_16
  | 0, 19 => Cell20_16.Oe20_16
  | 0, 20 => Cell21_16.Oe21_16
  | 0, 21 => Cell22_16.Oe22_16
  | 0, 22 => Cell23_16.Oe23_16
  | 0, 23 => Cell24_16.Oe24_16
  | 0, 24 => Cell25_16.Oe25_16
  | 0, 25 => Cell26_16.Oe26_16
  | 0, 26 => Cell27_16.Oe27_16
  | 1, 11 => Cell12_32.Oe12_32
  | 1, 12 => Cell13_32.Oe13_32
  | 1, 13 => Cell14_32.Oe14_32
  | 1, 14 => Cell15_32.Oe15_32
  | 1, 15 => Cell16_32.Oe16_32
  | 1, 16 => Cell17_32.Oe17_32
  | 1, 17 => Cell18_32.Oe18_32
  | 1, 18 => Cell19_32.Oe19_32
  | 1, 19 => Cell20_32.Oe20_32
  | 1, 20 => Cell21_32.Oe21_32
  | 1, 21 => Cell22_32.Oe22_32
  | 1, 22 => Cell23_32.Oe23_32
  | 1, 23 => Cell24_32.Oe24_32
  | 1, 24 => Cell25_32.Oe25_32
  | _, _ => { exactPayment := fun _ _ => 0, exactItems := fun _ _ => [] }

/-- Terminal guard table `G` for each of the 40 Product cells. -/
def productGuard (k : Fin 3) (i : Fin 28) : Mix.State → ℕ → ℚ :=
  match k.val, i.val with
  | 0, 8 => Cell9_16.G9_16
  | 0, 9 => Cell10_16.G10_16
  | 0, 10 => Cell11_16.G11_16
  | 0, 11 => Cell12_16.G12_16
  | 0, 12 => Cell13_16.G13_16
  | 0, 13 => Cell14_16.G14_16
  | 0, 14 => Cell15_16.G15_16
  | 0, 15 => Cell16_16.G16_16
  | 0, 16 => Cell17_16.G17_16
  | 0, 17 => Cell18_16.G18_16
  | 0, 18 => Cell19_16.G19_16
  | 0, 19 => Cell20_16.G20_16
  | 0, 20 => Cell21_16.G21_16
  | 0, 21 => Cell22_16.G22_16
  | 0, 22 => Cell23_16.G23_16
  | 0, 23 => Cell24_16.G24_16
  | 0, 24 => Cell25_16.G25_16
  | 0, 25 => Cell26_16.G26_16
  | 0, 26 => Cell27_16.G27_16
  | 1, 11 => Cell12_32.G12_32
  | 1, 12 => Cell13_32.G13_32
  | 1, 13 => Cell14_32.G14_32
  | 1, 14 => Cell15_32.G15_32
  | 1, 15 => Cell16_32.G16_32
  | 1, 16 => Cell17_32.G17_32
  | 1, 17 => Cell18_32.G18_32
  | 1, 18 => Cell19_32.G19_32
  | 1, 19 => Cell20_32.G20_32
  | 1, 20 => Cell21_32.G21_32
  | 1, 21 => Cell22_32.G22_32
  | 1, 22 => Cell23_32.G23_32
  | 1, 23 => Cell24_32.G24_32
  | 1, 24 => Cell25_32.G25_32
  | _, _ => fun _ _ => 0

/-- Scalar root-mean numerator table `scalar0` for the 37 Product cells with `q = i.val + 1 ≥ 9`. -/
def productScalar0 (k : Fin 3) (i : Fin 28) : ℕ → ℕ :=
  match k.val, i.val with
  | 0, 8 => Cell9_16.scalar0_9_16
  | 0, 9 => Cell10_16.scalar0_10_16
  | 0, 10 => Cell11_16.scalar0_11_16
  | 0, 11 => Cell12_16.scalar0_12_16
  | 0, 12 => Cell13_16.scalar0_13_16
  | 0, 13 => Cell14_16.scalar0_14_16
  | 0, 14 => Cell15_16.scalar0_15_16
  | 0, 15 => Cell16_16.scalar0_16_16
  | 0, 16 => Cell17_16.scalar0_17_16
  | 0, 17 => Cell18_16.scalar0_18_16
  | 0, 18 => Cell19_16.scalar0_19_16
  | 0, 19 => Cell20_16.scalar0_20_16
  | 0, 20 => Cell21_16.scalar0_21_16
  | 0, 21 => Cell22_16.scalar0_22_16
  | 0, 22 => Cell23_16.scalar0_23_16
  | 0, 23 => Cell24_16.scalar0_24_16
  | 0, 24 => Cell25_16.scalar0_25_16
  | 0, 25 => Cell26_16.scalar0_26_16
  | 0, 26 => Cell27_16.scalar0_27_16
  | 1, 11 => Cell12_32.scalar0_12_32
  | 1, 12 => Cell13_32.scalar0_13_32
  | 1, 13 => Cell14_32.scalar0_14_32
  | 1, 14 => Cell15_32.scalar0_15_32
  | 1, 15 => Cell16_32.scalar0_16_32
  | 1, 16 => Cell17_32.scalar0_17_32
  | 1, 17 => Cell18_32.scalar0_18_32
  | 1, 18 => Cell19_32.scalar0_19_32
  | 1, 19 => Cell20_32.scalar0_20_32
  | 1, 20 => Cell21_32.scalar0_21_32
  | 1, 21 => Cell22_32.scalar0_22_32
  | 1, 22 => Cell23_32.scalar0_23_32
  | 1, 23 => Cell24_32.scalar0_24_32
  | 1, 24 => Cell25_32.scalar0_25_32
  | _, _ => fun _ => 0

/-- Uniform root lane cap profile `L` across all 40 Product cells
    (for `q ≤ 8`, every `j : Fin q` satisfies `j.val < 8`, reducing to `scRoot * V 0 (rsRoot j) r`). -/
def productL (k : Fin 3) (i : Fin 28) : Fin (i.val + 1) → ℕ → ℚ :=
  CellCommon.LRootGe9 (Event.width k) (i.val + 1) (productPage k i) (productScalar0 k i)

/-- Admissibility `OffersOK (i.val + 1) (productExactOffers k i)` for all 40 Product cells. -/
theorem productOffersOK (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells) :
    OffersOK (i.val + 1) (productExactOffers k i) := by
  have hp : isProductCell k i := (not_mem_alignedCells_iff k i).mp h
  rcases k with ⟨kv, hkv⟩
  rcases i with ⟨iv, hiv⟩
  rcases kv with _ | _ | _ | kv
  · rcases iv with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | iv
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exact Cell9_16.hOe9_16
    · exact Cell10_16.hOe10_16
    · exact Cell11_16.hOe11_16
    · exact Cell12_16.hOe12_16
    · exact Cell13_16.hOe13_16
    · exact Cell14_16.hOe14_16
    · exact Cell15_16.hOe15_16
    · exact Cell16_16.hOe16_16
    · exact Cell17_16.hOe17_16
    · exact Cell18_16.hOe18_16
    · exact Cell19_16.hOe19_16
    · exact Cell20_16.hOe20_16
    · exact Cell21_16.hOe21_16
    · exact Cell22_16.hOe22_16
    · exact Cell23_16.hOe23_16
    · exact Cell24_16.hOe24_16
    · exact Cell25_16.hOe25_16
    · exact Cell26_16.hOe26_16
    · exact Cell27_16.hOe27_16
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; omega
  · rcases iv with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | iv
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exact Cell12_32.hOe12_32
    · exact Cell13_32.hOe13_32
    · exact Cell14_32.hOe14_32
    · exact Cell15_32.hOe15_32
    · exact Cell16_32.hOe16_32
    · exact Cell17_32.hOe17_32
    · exact Cell18_32.hOe18_32
    · exact Cell19_32.hOe19_32
    · exact Cell20_32.hOe20_32
    · exact Cell21_32.hOe21_32
    · exact Cell22_32.hOe22_32
    · exact Cell23_32.hOe23_32
    · exact Cell24_32.hOe24_32
    · exact Cell25_32.hOe25_32
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; omega
  · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
  · exfalso; omega

/-- Exact-pinned `Receipt` across all 40 Product cells. -/
theorem productReceiptV2 (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells) :
    Receipt (i.val + 1) (productPage k i)
      (roundOffers (productExactOffers k i)) (productGuard k i) := by
  have hp : isProductCell k i := (not_mem_alignedCells_iff k i).mp h
  rcases k with ⟨kv, hkv⟩
  rcases i with ⟨iv, hiv⟩
  rcases kv with _ | _ | _ | kv
  · rcases iv with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | iv
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exact Cell9_16.receipt9_16
    · exact Cell10_16.receipt10_16
    · exact Cell11_16.receipt11_16
    · exact Cell12_16.receipt12_16
    · exact Cell13_16.receipt13_16
    · exact Cell14_16.receipt14_16
    · exact Cell15_16.receipt15_16
    · exact Cell16_16.receipt16_16
    · exact Cell17_16.receipt17_16
    · exact Cell18_16.receipt18_16
    · exact Cell19_16.receipt19_16
    · exact Cell20_16.receipt20_16
    · exact Cell21_16.receipt21_16
    · exact Cell22_16.receipt22_16
    · exact Cell23_16.receipt23_16
    · exact Cell24_16.receipt24_16
    · exact Cell25_16.receipt25_16
    · exact Cell26_16.receipt26_16
    · exact Cell27_16.receipt27_16
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; omega
  · rcases iv with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | iv
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exact Cell12_32.receipt12_32
    · exact Cell13_32.receipt13_32
    · exact Cell14_32.receipt14_32
    · exact Cell15_32.receipt15_32
    · exact Cell16_32.receipt16_32
    · exact Cell17_32.receipt17_32
    · exact Cell18_32.receipt18_32
    · exact Cell19_32.receipt19_32
    · exact Cell20_32.receipt20_32
    · exact Cell21_32.receipt21_32
    · exact Cell22_32.receipt22_32
    · exact Cell23_32.receipt23_32
    · exact Cell24_32.receipt24_32
    · exact Cell25_32.receipt25_32
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
    · exfalso; omega
  · exfalso; unfold isProductCell at hp; dsimp only at hp; omega
  · exfalso; omega

/-- Guard nonnegativity `0 ≤ productGuard k i s r` across all `(k, i)`. -/
theorem productGuard_nonneg (k : Fin 3) (i : Fin 28) (s : Mix.State) (r : ℕ) :
    0 ≤ productGuard k i s r := by
  rcases k with ⟨kv, hkv⟩
  rcases i with ⟨iv, hiv⟩
  rcases kv with _ | _ | _ | kv
  · rcases iv with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | iv
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
    · exfalso; omega
  · rcases iv with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | iv
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exfalso; omega
  · exact le_rfl
  · exfalso; omega

/-- Polymorphic 40-cell `Reentry.CellTableCV2 k i` constructor with uniform data fields. -/
def productCellTableV2Of (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells)
    {C : Type} [Fintype C]
    (ν : Fin (i.val + 1) → Short2755.Primary.RateAudit.Law C)
    (Z : Fin (i.val + 1) → C → ℚ)
    (hZ : ∀ j c, 0 ≤ Z j c)
    (hscalar : 9 ≤ i.val + 1 → CellCommon.ScalarRootBound k ν Z (productL k i)) :
    Reentry.CellTableCV2 k i where
  ι := Fin (i.val + 1)
  C := C
  finι := inferInstance
  finC := inferInstance
  w := CellCommon.wRoot (Event.width k) (i.val + 1)
  ν := ν
  Z := Z
  L := productL k i
  a := CellCommon.aOf k
  b := CellCommon.bOf k
  t16 := CellCommon.t16Of k
  hw0 := CellCommon.hw0Root (Event.width k) (i.val + 1)
  hZ := hZ
  ha := CellCommon.haOf k
  hb := CellCommon.hbOf k
  hab := CellCommon.habOf k
  ht := CellCommon.ht16Of k
  hwid := CellCommon.hwidOf k
  q := i.val + 1
  V := productPage k i
  Oe := productExactOffers k i
  hOe := productOffersOK k i h
  G := productGuard k i
  R := productReceiptV2 k i h
  st := fun j : Fin (i.val + 1) => j.val < 8
  rs := CellCommon.rsRoot
  sc := CellCommon.scRoot (Event.width k) (i.val + 1)
  hroot := fun j hj => CellCommon.hroot_of_lt8 j hj
  hsc := fun j _ => CellCommon.hscRoot (Event.width k) (i.val + 1) j
  hL := fun j hj _ => if_pos hj
  scalarLane := fun j hj r hr => by
    by_cases h9 : 9 ≤ i.val + 1
    · exact CellCommon.scalarLane_of_bound k ν Z hZ (productL k i)
        (CellCommon.t16Of k) (CellCommon.ht16Of k)
        (fun j' hj' r' => by
          unfold productL CellCommon.LRootGe9
          rw [if_neg hj', if_neg hj'])
        (hscalar h9) j hj r hr
    · exfalso
      have hlt : j.val < 8 := lt_of_lt_of_le j.isLt (by omega)
      exact hj hlt

/-! ### `Uniform2752FinalPProductRootV2` Specialization (`CProd`, `nuLawProd`, `ZProd`) -/

/-- Unconditional nonnegativity `0 ≤ Reentry.ZProd k q c` on `Reentry.CProd k q`. -/
theorem ZProd_nonneg (k : Fin 3) (q : ℕ) (c : Reentry.CProd k q) :
    0 ≤ Reentry.ZProd k q c :=
  ZProd_nonneg_root k q c

/-- 40-cell `Reentry.CellTableCV2 k i` specialized to `(Reentry.CProd k (i.val + 1), Reentry.ZProd)`
    for any `RateAudit.Law` family `ν`. -/
def productCellTableV2LawProd (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells)
    (ν : Fin (i.val + 1) → Short2755.Primary.RateAudit.Law (Reentry.CProd k (i.val + 1)))
    (hscalar : 9 ≤ i.val + 1 →
      CellCommon.ScalarRootBound k ν (fun _ => Reentry.ZProd k (i.val + 1)) (productL k i)) :
    Reentry.CellTableCV2 k i :=
  productCellTableV2Of k i h ν (fun _ => Reentry.ZProd k (i.val + 1))
    (fun _ => ZProd_nonneg k (i.val + 1)) hscalar

/-- 40-cell `Reentry.CellTableCV2 k i` specialized directly to the status-(a) Product root law
    `(Reentry.CProd k (i.val + 1), nuLawProd k (i.val + 1), Reentry.ZProd k (i.val + 1))`. -/
def productCellTableV2Prod (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells)
    (hscalar : 9 ≤ i.val + 1 →
      CellCommon.ScalarRootBound k
        (fun j => nuLawProd k (i.val + 1) (j.val + 1))
        (fun _ => Reentry.ZProd k (i.val + 1)) (productL k i)) :
    Reentry.CellTableCV2 k i :=
  productCellTableV2LawProd k i h
    (fun j => nuLawProd k (i.val + 1) (j.val + 1)) hscalar

/-- Assembly of `Reentry.CellDataC k i` from `productCellTableV2Of` and the three physical bounds
    `(hfeeAt, M, rootCost)`. -/
def productCellDataCOf (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells)
    {C : Type} [Fintype C]
    (ν : Fin (i.val + 1) → Short2755.Primary.RateAudit.Law C)
    (Z : Fin (i.val + 1) → C → ℚ)
    (hZ : ∀ j c, 0 ≤ Z j c)
    (hscalar : 9 ≤ i.val + 1 → CellCommon.ScalarRootBound k ν Z (productL k i))
    (hfeeAt : ∀ θ : ℚ, 0 ≤ θ →
      Reentry.rd k i (Reentry.ordFeeAt θ) ≤
        ∑ j : Fin (i.val + 1),
          CellCommon.wRoot (Event.width k) (i.val + 1) j * Reentry.fee1 (ν j) (Z j) θ)
    (M : Model (i.val + 1) (roundOffers (productExactOffers k i))
      (productGuard k i) (CstPhysV2 k (i.val + 1) (productExactOffers k i)))
    (rootCost : ∀ j : Fin (i.val + 1), j.val < 8 → ∀ r, r ≤ 48 →
      Reentry.fee1 (ν j) (Z j) (Reentry.Th (CellCommon.t16Of k) r) ≤
        Load.unitCap k * (CellCommon.scRoot (Event.width k) (i.val + 1) j *
          CstPhysV2 k (i.val + 1) (productExactOffers k i) 0 (CellCommon.rsRoot j) r)) :
    Reentry.CellDataC k i :=
  (productCellTableV2Of k i h ν Z hZ hscalar).toC.toData hfeeAt M rootCost

/-- Assembly of `Reentry.CellDataC k i` on `(nuLawProd, ZProd)` with `hZ` (`ZProd_nonneg_root`)
    and `hfeeAt` (`hfeeAt_prod`) already discharged. -/
def productCellDataCProd (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells)
    (hscalar : 9 ≤ i.val + 1 →
      CellCommon.ScalarRootBound k
        (fun j => nuLawProd k (i.val + 1) (j.val + 1))
        (fun _ => Reentry.ZProd k (i.val + 1)) (productL k i))
    (M : Model (i.val + 1) (roundOffers (productExactOffers k i))
      (productGuard k i) (CstPhysV2 k (i.val + 1) (productExactOffers k i)))
    (rootCost : ∀ j : Fin (i.val + 1), j.val < 8 → ∀ r, r ≤ 48 →
      Reentry.fee1 (nuLawProd k (i.val + 1) (j.val + 1))
        (Reentry.ZProd k (i.val + 1)) (Reentry.Th (CellCommon.t16Of k) r) ≤
        Load.unitCap k * (CellCommon.scRoot (Event.width k) (i.val + 1) j *
          CstPhysV2 k (i.val + 1) (productExactOffers k i) 0 (CellCommon.rsRoot j) r)) :
    Reentry.CellDataC k i :=
  productCellDataCOf k i h
    (fun j => nuLawProd k (i.val + 1) (j.val + 1))
    (fun _ => Reentry.ZProd k (i.val + 1))
    (fun _ => ZProd_nonneg k (i.val + 1))
    hscalar
    (hfeeAt_prod k i)
    M
    rootCost

/-- Direct specialization of `tables_of_receipts_storeC` to `alignedCells`. -/
theorem tables_of_product_cells_v2
    (D : ∀ k i, (k, i) ∉ alignedCells → Reentry.CellDataC k i) :
    (∀ k i, Reentry.tableRead Load.linearFee k i ≤
      Uniform2754.ChainDetailed.qMeanSC alignedCells D k i) ∧
    (∀ k i, Reentry.tableRead Draw2754P.trueDirectFee k i ≤
      Uniform2754.ChainDetailed.qFeeSC alignedCells D k i) ∧
    (∀ k i, Reentry.rd k i Draw2754P.ordDiag ≤
      Uniform2754.ChainDetailed.quoteDiagSC alignedCells D k i) :=
  Uniform2754.ChainDetailed.tables_of_receipts_storeC alignedCells D

#print axioms not_mem_alignedCells_iff
#print axioms productOffersOK
#print axioms productReceiptV2
#print axioms productGuard_nonneg
#print axioms productCellTableV2Of
#print axioms ZProd_nonneg
#print axioms productCellTableV2Prod
#print axioms productCellDataCOf
#print axioms productCellDataCProd
#print axioms tables_of_product_cells_v2
end
end Uniform2754.ChainDetailed.Product
