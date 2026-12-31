import Uniform2752FinalPProductCellTableC
import Uniform2752FinalPModelRecurV2
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
noncomputable section
end
end Uniform2754.ChainDetailed.Product
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section
structure CellTableCV2 (k : Fin 3) (i : Fin 28) where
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
 Oe : Uniform2754.ChainDetailed.Product.ExactOffers
 hOe : Uniform2754.ChainDetailed.Product.OffersOK q Oe
 G : PState → ℕ → ℚ
 R : Uniform2754.ChainDetailed.Product.Receipt q V
   (Uniform2754.ChainDetailed.Product.roundOffers Oe) G
 st : ι → Prop
 rs : ι → PState
 sc : ι → ℚ
 hroot : ∀ j, st j → Uniform2754.ChainDetailed.Product.Supported q 0 (rs j)
 hsc : ∀ j, st j → 0 ≤ sc j
 hL : ∀ j, st j → ∀ r, L j r = sc j * V 0 (rs j) r
 scalarLane : ∀ j, ¬ st j → ∀ r, r ≤ 48 →
  fee1 (ν j) (Z j) (Th t16 r) ≤ Load.unitCap k * L j r
attribute [instance] CellTableCV2.finι CellTableCV2.finC
variable {k : Fin 3} {i : Fin 28}
def CellTableCV2.toC (T : CellTableCV2 k i) : CellTableC k i where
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
 q := T.q
 V := T.V
 Cst := Uniform2754.ChainDetailed.Product.CstPhysV2 k T.q T.Oe
 O := Uniform2754.ChainDetailed.Product.roundOffers T.Oe
 G := T.G
 R := T.R
 st := T.st
 rs := T.rs
 sc := T.sc
 hroot := T.hroot
 hsc := T.hsc
 hL := T.hL
 scalarLane := T.scalarLane
#print axioms CellTableCV2.toC
end
end Short2755.Primary.RootGame.Alias29.Reentry
