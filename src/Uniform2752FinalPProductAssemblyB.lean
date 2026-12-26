import Uniform2752FinalPProductCellBoundsB
import Uniform2752FinalPProductAssembly

/-!
Statement and proofs; built by the lead before landing.

Statement first. `CellDataB k i`: the data of one Product cell with the corrected root hypothesis (A35), and `CellDataB.bounds`.
Adapted from `Uniform2752FinalPProductAssembly` (`CellData`, `CellData.lane`, `CellData.bounds`, on main); changes:
(1) the cell identities `hfee`, `hdiag`, `hrep` are replaced by the single field `hfeeAt : forall theta >= 0, rd k i (ordFeeAt theta) <= sum_j w j * fee1 (nu j) (Z j) theta` (`hrep` is proved: `repair_read`); `hmean` stays;
(2) the store receipt covers only the store roots: a predicate `st : iota -> Prop` (the roots `k' <= min q 8`), and `hroot`, `hsc`, `hL`, `rootCost` are required only for `st j`; the other roots (the scalar bank of `k' >= 9`, 37 cells) carry the lane inequality
directly: `scalarLane : forall j, not (st j) -> forall r <= 48, fee1 (nu j) (Z j) (Th t16 r) <= unitCap k * L j r` (status (c));
(3) `diagRoot := qCell a b L w` (`Uniform2752FinalPProductCellBoundsB`): the minimum over `d < 16` is outside the `w`-sum. `meanRoot`, `feeRoot` are as before.
`CellDataB.lane` is `Receipt.bound` on the store roots and `scalarLane` on the others; `CellDataB.bounds` is `cellBoundsB`:
`tableRead Load.linearFee k i <= repairRate k i + unitCap k * meanRoot`, `tableRead trueDirectFee k i <= repairRate k i + unitCap k * feeRoot`, `rd k i ordDiag <= unitCap k * diagRoot`.
Open inputs: `hfeeAt`, `hmean`, `M`, `rootCost`, `scalarLane` (status (c)); `R` is the checked data (status (a)). Joint satisfiability: not claimed (as for `CellData`; `st := fun _ => False` with `scalarLane` is the pure scalar cell).
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section

structure CellDataB (k : Fin 3) (i : Fin 28) where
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
  hmean : rd k i (fun p => p.first) ≤ Load.unitCap k * ∑ j, w j * L j 0
  q : ℕ
  V : PPage
  Cst : PPage
  O : Uniform2754.ChainDetailed.Product.Offers
  G : PState → ℕ → ℚ
  R : Uniform2754.ChainDetailed.Product.Receipt q V O G
  M : Uniform2754.ChainDetailed.Product.Model q O G Cst
  st : ι → Prop
  rs : ι → PState
  sc : ι → ℚ
  hroot : ∀ j, st j → Uniform2754.ChainDetailed.Product.Supported q 0 (rs j)
  hsc : ∀ j, st j → 0 ≤ sc j
  hL : ∀ j, st j → ∀ r, L j r = sc j * V 0 (rs j) r
  rootCost : ∀ j, st j → ∀ r, r ≤ 48 →
    fee1 (ν j) (Z j) (Th t16 r) ≤ Load.unitCap k * (sc j * Cst 0 (rs j) r)
  scalarLane : ∀ j, ¬ st j → ∀ r, r ≤ 48 →
    fee1 (ν j) (Z j) (Th t16 r) ≤ Load.unitCap k * L j r

attribute [instance] CellDataB.finι CellDataB.finC

variable {k : Fin 3} {i : Fin 28}

def CellDataB.meanRoot (d : CellDataB k i) : ℚ := ∑ j, d.w j * d.L j 0
def CellDataB.feeRoot (d : CellDataB k i) : ℚ := ∑ j, d.w j * Phi d.a d.b (d.L j) 0
def CellDataB.diagRoot (d : CellDataB k i) : ℚ := qCell d.a d.b d.L d.w

theorem CellDataB.lane (d : CellDataB k i) :
    ∀ j r, r ≤ 48 → fee1 (d.ν j) (d.Z j) (Th d.t16 r) ≤ Load.unitCap k * d.L j r := by
  intro j r hr
  by_cases h : d.st j
  · have hc : 0 ≤ Load.unitCap k := Load.capPos k
    refine (d.rootCost j h r hr).trans ?_
    rw [d.hL j h r]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (d.R.bound d.M 0 (by norm_num) (d.rs j) (d.hroot j h) r hr) (d.hsc j h)) hc
  · exact d.scalarLane j h r hr

theorem CellDataB.bounds (d : CellDataB k i) :
    tableRead Load.linearFee k i ≤ repairRate k i + Load.unitCap k * d.meanRoot ∧
    tableRead Draw2754P.trueDirectFee k i ≤ repairRate k i + Load.unitCap k * d.feeRoot ∧
    rd k i Draw2754P.ordDiag ≤ Load.unitCap k * d.diagRoot :=
  cellBoundsB k i d.w d.ν d.Z d.L d.a d.b d.t16 d.hw0 d.hZ d.ha d.hb d.hab d.ht d.hwid
    d.hfeeAt d.hmean d.lane

#print axioms CellDataB.lane
#print axioms CellDataB.bounds
end
end Short2755.Primary.RootGame.Alias29.Reentry
