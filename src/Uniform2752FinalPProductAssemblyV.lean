import Uniform2752FinalPProductAssemblyStoreC
import Uniform2752FinalPProductCellTableCV2
/-!
# Cell data against the checked page V (no Model, no physical page)

`CellDataV k i`: `CellDataC k i` with the fields `Cst`, `M`, `rootCost` replaced by

    rootCostV : ∀ j, st j → ∀ r, r ≤ 48 → fee1 (ν j) (Z j) (Th t16 r) ≤ unitCap k * (sc j * V 0 (rs j) r).

`rootCost` and `M` had one consumer, `CellDataC.lane`, which turned them into exactly this through
`R.bound M` (Cst ≤ V); so the hypothesis is strictly weaker (`CellDataC.toV`) and the
conclusions are unchanged:
* `CellDataV.lane`, `CellDataV.bounds` (the three bounds of `CellDataC.bounds`, same readouts);
* `qMeanSV`, `qFeeSV`, `quoteDiagSV`, `tables_of_receipts_storeV` (StoreC with `CellDataV`);
* `CellTableCV2.toV`: a version-2 cell table plus `hfeeAt` and `rootCostV` (no `M`).
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section

structure CellDataV (k : Fin 3) (i : Fin 28) where
  ι : Type
  C : Type
  finι : Fintype ι
  finC : Fintype C
  w : ι → ℚ
  ν : ι → Short2755.Primary.RateAudit.Law C
  Z : ι → C → ℚ
  L : ι → ℕ → ℚ
  a : ℚ
  b : ℚ
  t16 : ℚ
  hw0 : ∀ j, 0 ≤ w j
  hZ : ∀ j c, 0 ≤ Z j c
  ha : 0 ≤ a
  hb : 0 ≤ b
  hab : a + b = 1
  ht : 0 < t16
  hwid : (a + 2*b) * t16 = Moment.width
  hfeeAt : ∀ θ : ℚ, 0 ≤ θ → rd k i (ordFeeAt θ) ≤ ∑ j, w j * fee1 (ν j) (Z j) θ
  q : ℕ
  V : PPage
  O : Uniform2754.ChainDetailed.Product.Offers
  G : PState → ℕ → ℚ
  R : Uniform2754.ChainDetailed.Product.Receipt q V O G
  st : ι → Prop
  rs : ι → PState
  sc : ι → ℚ
  hroot : ∀ j, st j → Uniform2754.ChainDetailed.Product.Supported q 0 (rs j)
  hsc : ∀ j, st j → 0 ≤ sc j
  hL : ∀ j, st j → ∀ r, L j r = sc j * V 0 (rs j) r
  rootCostV : ∀ j, st j → ∀ r, r ≤ 48 →
    fee1 (ν j) (Z j) (Th t16 r) ≤ Load.unitCap k * (sc j * V 0 (rs j) r)
  scalarLane : ∀ j, ¬ st j → ∀ r, r ≤ 48 →
    fee1 (ν j) (Z j) (Th t16 r) ≤ Load.unitCap k * L j r

attribute [instance] CellDataV.finι CellDataV.finC

variable {k : Fin 3} {i : Fin 28}

def CellDataV.meanRoot (d : CellDataV k i) : ℚ := ∑ j, d.w j * d.L j 0
def CellDataV.feeRoot (d : CellDataV k i) : ℚ := ∑ j, d.w j * Phi d.a d.b (d.L j) 0
def CellDataV.diagRoot (d : CellDataV k i) : ℚ := qCell d.a d.b d.L d.w

theorem CellDataV.lane (d : CellDataV k i) :
    ∀ j r, r ≤ 48 → fee1 (d.ν j) (d.Z j) (Th d.t16 r) ≤ Load.unitCap k * d.L j r := by
  intro j r hr
  by_cases h : d.st j
  · rw [d.hL j h r]; exact d.rootCostV j h r hr
  · exact d.scalarLane j h r hr

theorem CellDataV.bounds (d : CellDataV k i) :
    tableRead Load.linearFee k i ≤ repairRate k i + Load.unitCap k * d.meanRoot ∧
    tableRead Draw2754P.trueDirectFee k i ≤ repairRate k i + Load.unitCap k * d.feeRoot ∧
    rd k i Draw2754P.ordDiag ≤ Load.unitCap k * d.diagRoot :=
  cellBoundsC k i d.w d.ν d.Z d.L d.a d.b d.t16 d.hw0 d.hZ d.ha d.hb d.hab d.ht d.hwid
    d.hfeeAt d.lane

/-- The old data give the new: `rootCostV` from `rootCost` and `R.bound M` (Cst ≤ V). -/
def CellDataC.toV (d : CellDataC k i) : CellDataV k i where
  ι := d.ι
  C := d.C
  finι := d.finι
  finC := d.finC
  w := d.w
  ν := d.ν
  Z := d.Z
  L := d.L
  a := d.a
  b := d.b
  t16 := d.t16
  hw0 := d.hw0
  hZ := d.hZ
  ha := d.ha
  hb := d.hb
  hab := d.hab
  ht := d.ht
  hwid := d.hwid
  hfeeAt := d.hfeeAt
  q := d.q
  V := d.V
  O := d.O
  G := d.G
  R := d.R
  st := d.st
  rs := d.rs
  sc := d.sc
  hroot := d.hroot
  hsc := d.hsc
  hL := d.hL
  rootCostV := fun j h r hr => (d.rootCost j h r hr).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (d.R.bound d.M 0 (by norm_num) (d.rs j) (d.hroot j h) r hr) (d.hsc j h))
      (Load.capPos k))
  scalarLane := d.scalarLane

theorem CellDataC.toV_meanRoot (d : CellDataC k i) : d.toV.meanRoot = d.meanRoot := rfl
theorem CellDataC.toV_feeRoot (d : CellDataC k i) : d.toV.feeRoot = d.feeRoot := rfl
theorem CellDataC.toV_diagRoot (d : CellDataC k i) : d.toV.diagRoot = d.diagRoot := rfl

/-- A version-2 cell table with `hfeeAt` and `rootCostV` (no Model, no physical page). -/
def CellTableCV2.toV (T : CellTableCV2 k i)
    (hfeeAt : ∀ θ : ℚ, 0 ≤ θ → rd k i (ordFeeAt θ) ≤ ∑ j, T.w j * fee1 (T.ν j) (T.Z j) θ)
    (rootCostV : ∀ j, T.st j → ∀ r, r ≤ 48 →
      fee1 (T.ν j) (T.Z j) (Th T.t16 r) ≤ Load.unitCap k * (T.sc j * T.V 0 (T.rs j) r)) :
    CellDataV k i where
  ι := T.ι
  C := T.C
  finι := T.finι
  finC := T.finC
  w := T.w
  ν := T.ν
  Z := T.Z
  L := T.L
  a := T.a
  b := T.b
  t16 := T.t16
  hw0 := T.hw0
  hZ := T.hZ
  ha := T.ha
  hb := T.hb
  hab := T.hab
  ht := T.ht
  hwid := T.hwid
  hfeeAt := hfeeAt
  q := T.q
  V := T.V
  O := Uniform2754.ChainDetailed.Product.roundOffers T.Oe
  G := T.G
  R := T.R
  st := T.st
  rs := T.rs
  sc := T.sc
  hroot := T.hroot
  hsc := T.hsc
  hL := T.hL
  rootCostV := rootCostV
  scalarLane := T.scalarLane

#print axioms CellDataV.lane
#print axioms CellDataV.bounds
#print axioms CellDataC.toV
#print axioms CellTableCV2.toV
end
end Short2755.Primary.RootGame.Alias29.Reentry

namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

def qMeanSV (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataV k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then ScalarStore.mean k i
    else repairRate k i + Load.unitCap k * (D k i h).meanRoot

def qFeeSV (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataV k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then ScalarStore.fee k i
    else repairRate k i + Load.unitCap k * (D k i h).feeRoot

def quoteDiagSV (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellDataV k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then ScalarStore.diag k i else Load.unitCap k * (D k i h).diagRoot

theorem tables_of_receipts_storeV (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → CellDataV k i) :
    (∀ k i, tableRead Load.linearFee k i ≤ qMeanSV A D k i) ∧
    (∀ k i, tableRead Draw2754P.trueDirectFee k i ≤ qFeeSV A D k i) ∧
    (∀ k i, rd k i Draw2754P.ordDiag ≤ quoteDiagSV A D k i) := by
  refine ⟨?_,?_,?_⟩
  · intro k i
    unfold qMeanSV
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]; exact (ScalarCell.scalarCell k i).bounds.1
    · rw [dif_neg hA]; exact (D k i hA).bounds.1
  · intro k i
    unfold qFeeSV
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]; exact (ScalarCell.scalarCell k i).bounds.2.1
    · rw [dif_neg hA]; exact (D k i hA).bounds.2.1
  · intro k i
    unfold quoteDiagSV
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]; exact (ScalarCell.scalarCell k i).bounds.2.2
    · rw [dif_neg hA]; exact (D k i hA).bounds.2.2

theorem quotes_empty (D : ∀ k i, (k,i) ∉ (∅ : Set (Fin 3 × Fin 28)) → CellDataV k i)
    (k : Fin 3) (i : Fin 28) (h : (k,i) ∉ (∅ : Set (Fin 3 × Fin 28))) :
    qMeanSV ∅ D k i = repairRate k i + Load.unitCap k * (D k i h).meanRoot ∧
    qFeeSV ∅ D k i = repairRate k i + Load.unitCap k * (D k i h).feeRoot ∧
    quoteDiagSV ∅ D k i = Load.unitCap k * (D k i h).diagRoot := by
  unfold qMeanSV qFeeSV quoteDiagSV
  rw [dif_neg h, dif_neg h, dif_neg h]
  exact ⟨rfl, rfl, rfl⟩

#print axioms quotes_empty
#print axioms tables_of_receipts_storeV
end
end Uniform2754.ChainDetailed
