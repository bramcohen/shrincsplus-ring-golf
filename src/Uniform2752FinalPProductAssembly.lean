import Uniform2752FinalPProductReceipt
import Uniform2752FinalPCellDiagMix

/-!
Statement and proofs; built by the lead before landing.

Statement first. `tables_of_receipts`: the three table hypotheses of `witnessed_point2752_36cComparisonTrue` (`cellMean`, `cellFee` on `Draw2754P.trueDirectFee`, `cellDiag` via `quoteMix`)
from, for each of the 40 Product cells, a store receipt with its physical model and root data, and for the 44 aligned cells nothing but the landed plan `P : Plan` with `h : Certified P`.
No old counterpart (new module); written from landed `Uniform2752FinalPProductCellBounds` (`cellBounds`, `rd`, `Phi`, `qRoot`), `Uniform2752FinalPProductReceipt` (`Receipt`, `Model`, `lane_of_receipt`),
`Uniform2752FinalPCellDiagMix` (`quoteMix`, `cellDiag_mix`), and for the aligned cells `firstCellRate`, `cellDirect` (Alias29ContactsGridDirect), `trueDirectFee_le`.
Data: `A : Set (Fin 3 x Fin 28)` the aligned cells, `D : forall k i, (k,i) notin A -> CellData k i`. `CellData k i` bundles, for one Product cell: the root index `iota` and coin type `C` (finite), weights `w`, laws `nu`,
scores `Z`, readouts `L`, `a b t16` with the `cellBounds` side conditions; the cell identities `hfee hdiag hrep hmean` (status (c): OPEN, the physical items 11-12 and the root decomposition); and the receipt part
`R : Receipt q V O G`, `M : Model q O G Cst`, `rs sc hroot hsc hL rootCost` (`Receipt` is the checked data, `M` and `rootCost` status (c)).
Tables: `qMeanT P A D k i := repairRate k i + (quoteFirst P k i if (k,i) in A else unitCap k * sum_j w j * L j 0)`, `qFeeT P A D k i := repairRate k i + (quoteOwners P k i if (k,i) in A else unitCap k *
sum_j w j * Phi a b (L j) 0)`, `quoteDiagT P A D := quoteMix P A (fun k i => unitCap k * sum_j w j * qRoot a b (L j))` (off `A`; `0` on `A`).
Aligned cells: mean `firstCellRate h` (landed, `Certified P`); fee `cellDirect` (landed, loose `Load.directFee <= repairRate + quoteOwners P`) composed with `trueDirectFee_le` (so the aligned fee bound is the
loose one, no new fee data); diag `cellDiag_first` through `cellDiag_mix`. All on main, so no hypothesis is added for the aligned cells besides `Certified P`.
Conclusion: `tables_of_receipts : (forall k i, tableRead Load.linearFee k i <= qMeanT P A D k i) /\ (forall k i, tableRead trueDirectFee k i <= qFeeT P A D k i) /\ (forall k i, rd k i ordDiag <= quoteDiagT P A D k i)`.
Open inputs: `CellData` fields `hfee hdiag hrep hmean M rootCost` (status (c)), the receipts `R` (checked data, status (a)), `Certified P` (status (b), landed plan). Joint satisfiability: not claimed (zero data
`w = 0`, `Cst = 0`, `V = 0` satisfy the fields only for cells whose true tables vanish).
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section

abbrev PPage := Uniform2754.ChainDetailed.Page
abbrev PState := Uniform2754.ChainCompact.Mix.State

/-- One Product cell: the root decomposition of the cell reads, the lane identification and the store receipt. -/
structure CellData (k : Fin 3) (i : Fin 28) where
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
  hfee : rd k i Draw2754P.ordFee0 = ∑ j, w j * fee1 (ν j) (Z j) Moment.width
  hdiag : rd k i Draw2754P.ordDiag = ∑ j, w j * diag1 (ν j) (Z j)
  hrep : rd k i (fun p => p.repair) = repairRate k i
  hmean : rd k i (fun p => p.first) ≤ Load.unitCap k * ∑ j, w j * L j 0
  q : ℕ
  V : PPage
  Cst : PPage
  O : Uniform2754.ChainDetailed.Product.Offers
  G : PState → ℕ → ℚ
  R : Uniform2754.ChainDetailed.Product.Receipt q V O G
  M : Uniform2754.ChainDetailed.Product.Model q O G Cst
  rs : ι → PState
  sc : ι → ℚ
  hroot : ∀ j, Uniform2754.ChainDetailed.Product.Supported q 0 (rs j)
  hsc : ∀ j, 0 ≤ sc j
  hL : ∀ j r, L j r = sc j * V 0 (rs j) r
  rootCost : ∀ j r, r ≤ 48 →
    fee1 (ν j) (Z j) (Th t16 r) ≤ Load.unitCap k * (sc j * Cst 0 (rs j) r)

attribute [instance] CellData.finι CellData.finC

variable {k : Fin 3} {i : Fin 28}

def CellData.meanRoot (d : CellData k i) : ℚ := ∑ j, d.w j * d.L j 0
def CellData.feeRoot (d : CellData k i) : ℚ := ∑ j, d.w j * Phi d.a d.b (d.L j) 0
def CellData.diagRoot (d : CellData k i) : ℚ := ∑ j, d.w j * qRoot d.a d.b (d.L j)

theorem CellData.lane (d : CellData k i) :
    ∀ j r, r ≤ 48 → fee1 (d.ν j) (d.Z j) (Th d.t16 r) ≤ Load.unitCap k * d.L j r :=
  Uniform2754.ChainDetailed.Product.lane_of_receipt k d.R d.M d.ν d.Z d.t16 d.rs d.sc d.L
    d.hroot d.hsc d.hL d.rootCost

theorem CellData.bounds (d : CellData k i) :
    tableRead Load.linearFee k i ≤ repairRate k i + Load.unitCap k * d.meanRoot ∧
    tableRead Draw2754P.trueDirectFee k i ≤ repairRate k i + Load.unitCap k * d.feeRoot ∧
    rd k i Draw2754P.ordDiag ≤ Load.unitCap k * d.diagRoot :=
  cellBounds k i d.w d.ν d.Z d.L d.a d.b d.t16 d.hw0 d.hZ d.ha d.hb d.hab d.ht d.hwid
    d.hfee d.hdiag d.hrep d.hmean d.lane

def qMeanT (P : Plan) (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellData k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then repairRate k i + quoteFirst P k i
    else repairRate k i + Load.unitCap k * (D k i h).meanRoot

def qFeeT (P : Plan) (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellData k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then repairRate k i + quoteOwners P k i
    else repairRate k i + Load.unitCap k * (D k i h).feeRoot

def qDiagT (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellData k i) : Rates :=
  fun k i => if h : (k,i) ∈ A then 0 else Load.unitCap k * (D k i h).diagRoot

def quoteDiagT (P : Plan) (A : Set (Fin 3 × Fin 28)) (D : ∀ k i, (k,i) ∉ A → CellData k i) : Rates :=
  quoteMix P A (qDiagT A D)

theorem tables_of_receipts {P : Plan} (h : Certified P) (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → CellData k i) :
    (∀ k i, tableRead Load.linearFee k i ≤ qMeanT P A D k i) ∧
    (∀ k i, tableRead Draw2754P.trueDirectFee k i ≤ qFeeT P A D k i) ∧
    (∀ k i, rd k i Draw2754P.ordDiag ≤ quoteDiagT P A D k i) := by
  refine ⟨?_,?_,?_⟩
  · intro k i
    unfold qMeanT
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      exact firstCellRate k h i
    · rw [dif_neg hA]
      exact (D k i hA).bounds.1
  · intro k i
    unfold qFeeT
    by_cases hA : (k,i) ∈ A
    · rw [dif_pos hA]
      have e1 : tableRead Draw2754P.trueDirectFee k i ≤ tableRead Load.directFee k i :=
        avgMono (fun b => Draw2754P.trueDirectFee_le _)
      have e2 : tableRead Load.directFee k i ≤ repairRate k i + quoteOwners P k i :=
        cellDirect k (Nat.succ_pos i.val) i.isLt (h.nz k i) (h.step k i) (h.last k i)
      exact e1.trans e2
    · rw [dif_neg hA]
      exact (D k i hA).bounds.2.1
  · have hq : ∀ k i, (k,i) ∉ A →
        (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ qDiagT A D k i := by
      intro k i hA
      unfold qDiagT
      rw [dif_neg hA]
      exact (D k i hA).bounds.2.2
    intro k i
    exact cellDiag_mix h A (qDiagT A D) hq k i

#print axioms CellData.lane
#print axioms CellData.bounds
#print axioms tables_of_receipts
end
end Short2755.Primary.RootGame.Alias29.Reentry
