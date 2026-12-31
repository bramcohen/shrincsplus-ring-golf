import Uniform2752FinalPProductCellBoundsC
import Uniform2752FinalPProductAssembly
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
end
end Short2755.Primary.RootGame.Alias29.Reentry
