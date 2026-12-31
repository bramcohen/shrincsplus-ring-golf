import Uniform2752FinalPProductAssemblyC
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section
structure CellTableC (k : Fin 3) (i : Fin 28) where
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
 q : ℕ
 V : PPage
 Cst : PPage
 O : Uniform2754.ChainDetailed.Product.Offers
 G : PState → ℕ → ℚ
 R : Uniform2754.ChainDetailed.Product.Receipt q V O G
 st : ι → Prop
 rs : ι → PState
 sc : ι → ℚ
 hroot : ∀ j, st j → Uniform2754.ChainDetailed.Product.Supported q 0 (rs j)
 hsc : ∀ j, st j → 0 ≤ sc j
 hL : ∀ j, st j → ∀ r, L j r = sc j * V 0 (rs j) r
 scalarLane : ∀ j, ¬ st j → ∀ r, r ≤ 48 →
  fee1 (ν j) (Z j) (Th t16 r) ≤ Load.unitCap k * L j r
attribute [instance] CellTableC.finι CellTableC.finC
variable {k : Fin 3} {i : Fin 28}
def CellTableC.toData (T : CellTableC k i)
    (hfeeAt : ∀ θ : ℚ, 0 ≤ θ → rd k i (ordFeeAt θ) ≤ ∑ j, T.w j * fee1 (T.ν j) (T.Z j) θ)
    (M : Uniform2754.ChainDetailed.Product.Model T.q T.O T.G T.Cst)
    (rootCost : ∀ j, T.st j → ∀ r, r ≤ 48 →
      fee1 (T.ν j) (T.Z j) (Th T.t16 r) ≤ Load.unitCap k * (T.sc j * T.Cst 0 (T.rs j) r)) :
    CellDataC k i where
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
 Cst := T.Cst
 O := T.O
 G := T.G
 R := T.R
 M := M
 st := T.st
 rs := T.rs
 sc := T.sc
 hroot := T.hroot
 hsc := T.hsc
 hL := T.hL
 rootCost := rootCost
 scalarLane := T.scalarLane
#print axioms CellTableC.toData
end
end Short2755.Primary.RootGame.Alias29.Reentry
