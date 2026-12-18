import Alias29PartialPoint
import Alias29ContactsPairCutCombine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable (k : Fin 3) (n : ℕ) (b : Fin 11) (d : Fin 4)
def suffixMean (w : Path) (a : Fin n → Path) := avg (later b d w a)
theorem suffixPos (w : Path) (a : Fin n → Path) : 0 ≤ suffixMean n b d w a :=
  div_nonneg (sum_nonneg fun _ _ => laterPos ..) (Nat.cast_nonneg _)
def offerFee (z : Core k) : Cut.Fee (Fin n) :=
  fun i => charge b d (routeOf k z) i (suffixMean n b d (routeOf k z))
def offerBill (V : Core k → Amount (Fin n)) (z : Core k) : Cut.Bill (Fin n) :=
  fun i g => max 0 (partialCost (Event.width k) (routeOf k z) b d i defer (V z) g)
theorem offer (V : Core k → Amount (Fin n))
    (nn : ∀ z g r, 0 ≤ V z g r)
    (next : ∀ z, Bridge (routeOf k) Prod.fst (routeOf k z) b defer
      (suffixMean n b d (routeOf k z)) (V z)) (z : Core k) :
    Cut.Offer k z b.val (offerFee k n b d z) (offerBill k n b d V z) where
  low := by
    intro i a
    unfold offerFee charge
    apply sum_nonneg
    intro m _
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro y _
    rw [realWord]
    split
    · exact mul_nonneg (nonnegAvg _) (suffixPos ..)
    exact le_rfl
  high _ _ := le_max_left _ _
  transfer := by
    intro i S M g hp old
    have hu := widthOK k
    have hw : ((routeOf k z).site 0).val < Event.width k := z.1.isLt
    have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))
    exact (partialStep hu hw b d i defer safeDefer (suffixPos n b d (routeOf k z)) (nn z)
      (next z) S M g hp old).trans (mul_le_mul_of_nonneg_left (le_max_right ..)
      (prod_nonneg fun j _ => nz j))
theorem cell {V : Core k → Amount (Fin n)} {U : Coin → Cut.Bill (Fin n)} {Q : Quotes (Fin n)}
    (nn : ∀ z g r, 0 ≤ V z g r)
    (next : ∀ z, Bridge (routeOf k) Prod.fst (routeOf k z) b defer
      (suffixMean n b d (routeOf k z)) (V z))
    (projection : ∀ z : Core k, ∀ bit j g, Restrict b.val g →
      offerBill k n b d V z j g ≤ U (takeChanges (z.2,bit)) j g)
    (t : Cut.Table (Event.width k) b.val U Q) :
    occurrenceCost (deepAt (4*b.val+d.val)) k n ≤ Load.unitCap k * Paired.normalized (Event.width k) false Q :=
  Cut.assemble k n b.val (4*b.val+d.val) (by omega) (by omega) _ (fun _ _ e => e)
    (point k b d) (fun z => residual b d (routeOf k z)) (offer k n b d V nn next) projection t
#print axioms cell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
