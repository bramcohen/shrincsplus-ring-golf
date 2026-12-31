import Uniform2752FinalPProductCellBoundsB
import Uniform2752FinalPProductAssembly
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
end
end Short2755.Primary.RootGame.Alias29.Reentry
