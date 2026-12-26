import Uniform2752FinalPProductCellTableC
import Uniform2752FinalPModelRecurV2

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart): the version-2 cell table, R3's last step. `CellTableCV2 k i` is
`CellTableC k i` (Uniform2752FinalPProductCellTableC, on main) with the rounded offers and the
cost page pinned to the exact offers:
* it carries the EXACT offers `Oe : ExactOffers` and `hOe : OffersOK q Oe` (nonnegative payments
  and weights, supported successors with nonnegative outcome weights);
* the offers of the receipt are `roundOffers Oe` (payment `ceiling`, item weight
  `ceiling(wt)` with `wt` scaled by `2^20` like the payment, shift and successors unchanged), so `R : Receipt q V (roundOffers Oe) G`;
* the cost page is `CstPhysV2 k q Oe`, built from the exact offers;
* every other field is that of `CellTableC` (`ι C w ν Z L a b t16 hw0 .. hwid q V G st rs sc hroot
  hsc hL scalarLane`).
`CellTableCV2.toC : CellTableCV2 k i -> CellTableC k i` has `O := roundOffers Oe` and
`Cst := CstPhysV2 k q Oe`; `CellTableCV2.bounds` is `CellTableC.bounds` for it, with the model
clause `M : Product.Model q (roundOffers Oe) G (CstPhysV2 k q Oe)` (supplied by `modelRecurV2`)
and the physical dominance `rootCost` against `CstPhysV2 k q Oe` as hypotheses.
Generator contract (CandidateProduct.py:240-271): `Oe.exactItems j s` has one item per term of the
generator's item list for state `s` at block `j`, in the same order, with the exact weight
`Oe.wt = 2^20 * weight * share * part`, the shift and the successors, and `Oe.exactPayment j s` is the payment in the generator's scaled
units. `roundOffers_items_length` and `roundOffers_payment` say the rounding is item for item (same
count; shift and successors are unchanged by the definition of `roundOffers`, the weight is
`ceiling(wt)`), so the receipt's items correspond to the generator's terms. Zero offers are excluded by the
generator contract, not by `OffersOK`.
The hypotheses are jointly satisfiable: as `CellTableC`, with `Oe` the offers of the generator.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
noncomputable section

theorem roundOffers_items_length (Oe : ExactOffers) (j : ℕ) (s : Mix.State) :
    ((roundOffers Oe).items j s).length = (Oe.exactItems j s).length := by
  simp [roundOffers]

theorem roundOffers_payment (Oe : ExactOffers) (j : ℕ) (s : Mix.State) :
    (roundOffers Oe).payment j s = ((⌈Oe.exactPayment j s⌉ : ℤ) : ℚ) := rfl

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

theorem CellTableCV2.bounds (T : CellTableCV2 k i)
    (hfeeAt : ∀ θ : ℚ, 0 ≤ θ → rd k i (ordFeeAt θ) ≤ ∑ j, T.w j * fee1 (T.ν j) (T.Z j) θ)
    (M : Uniform2754.ChainDetailed.Product.Model T.q
      (Uniform2754.ChainDetailed.Product.roundOffers T.Oe) T.G
      (Uniform2754.ChainDetailed.Product.CstPhysV2 k T.q T.Oe))
    (rootCost : ∀ j, T.st j → ∀ r, r ≤ 48 →
      fee1 (T.ν j) (T.Z j) (Th T.t16 r) ≤ Load.unitCap k *
        (T.sc j * Uniform2754.ChainDetailed.Product.CstPhysV2 k T.q T.Oe 0 (T.rs j) r)) :
    tableRead Load.linearFee k i ≤ repairRate k i +
      Load.unitCap k * (T.toC.toData hfeeAt M rootCost).meanRoot ∧
    tableRead Draw2754P.trueDirectFee k i ≤ repairRate k i +
      Load.unitCap k * (T.toC.toData hfeeAt M rootCost).feeRoot ∧
    rd k i Draw2754P.ordDiag ≤ Load.unitCap k * (T.toC.toData hfeeAt M rootCost).diagRoot :=
  T.toC.bounds hfeeAt M rootCost

#print axioms CellTableCV2.toC
#print axioms CellTableCV2.bounds
end
end Short2755.Primary.RootGame.Alias29.Reentry
