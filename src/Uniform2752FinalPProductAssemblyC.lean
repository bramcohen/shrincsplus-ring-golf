import Uniform2752FinalPProductCellBoundsC
import Uniform2752FinalPProductAssembly

/-!
Statement and proofs; built by the lead before landing.

Statement first. `CellDataC k i` and `CellDataC.bounds`: `CellDataB` (Uniform2752FinalPProductAssemblyB, on main) without the field `hmean` (it is proved in `cellBoundsC`, Uniform2752FinalPProductCellBoundsC);
every other field (`hfeeAt`, `st`, `hroot`, `hsc`, `hL`, `rootCost`, `scalarLane`, `R`, `M`, ...) and the three conclusions are unchanged, with `meanRoot`, `feeRoot`, `diagRoot` as in `CellDataB`.
Adapted from `Uniform2752FinalPProductAssemblyB`; changes: `hmean` removed, `cellBoundsB` -> `cellBoundsC`, `B` -> `C` in the names. Open inputs: `hfeeAt`, `M`, `rootCost`, `scalarLane` (status (c)); `R` is the checked data (status (a)).
Joint satisfiability: not claimed.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section

structure CellDataC (k : Fin 3) (i : Fin 28) where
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

attribute [instance] CellDataC.finι CellDataC.finC

variable {k : Fin 3} {i : Fin 28}

def CellDataC.meanRoot (d : CellDataC k i) : ℚ := ∑ j, d.w j * d.L j 0
def CellDataC.feeRoot (d : CellDataC k i) : ℚ := ∑ j, d.w j * Phi d.a d.b (d.L j) 0
def CellDataC.diagRoot (d : CellDataC k i) : ℚ := qCell d.a d.b d.L d.w

theorem CellDataC.lane (d : CellDataC k i) :
    ∀ j r, r ≤ 48 → fee1 (d.ν j) (d.Z j) (Th d.t16 r) ≤ Load.unitCap k * d.L j r := by
  intro j r hr
  by_cases h : d.st j
  · have hc : 0 ≤ Load.unitCap k := Load.capPos k
    refine (d.rootCost j h r hr).trans ?_
    rw [d.hL j h r]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (d.R.bound d.M 0 (by norm_num) (d.rs j) (d.hroot j h) r hr) (d.hsc j h)) hc
  · exact d.scalarLane j h r hr

theorem CellDataC.bounds (d : CellDataC k i) :
    tableRead Load.linearFee k i ≤ repairRate k i + Load.unitCap k * d.meanRoot ∧
    tableRead Draw2754P.trueDirectFee k i ≤ repairRate k i + Load.unitCap k * d.feeRoot ∧
    rd k i Draw2754P.ordDiag ≤ Load.unitCap k * d.diagRoot :=
  cellBoundsC k i d.w d.ν d.Z d.L d.a d.b d.t16 d.hw0 d.hZ d.ha d.hb d.hab d.ht d.hwid
    d.hfeeAt d.lane

#print axioms CellDataC.lane
#print axioms CellDataC.bounds
end
end Short2755.Primary.RootGame.Alias29.Reentry
