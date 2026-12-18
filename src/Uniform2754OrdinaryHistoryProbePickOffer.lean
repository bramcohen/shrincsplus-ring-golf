import Uniform2754OrdinaryHistoryProbePickFunded
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalRanks Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

variable (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Wide.History2754.Witness.Strategy (Fin n))
theorem outerOffer (b : Core k) (nn : ∀ m g r,0 ≤ V m g r)
    (next : ∀ m,FundedBridge (routeOf k) Prod.fst (routeOf k b) 7 defer
      (averaged (routeOf k b) d m) (V m)) :
    Cut.Offer k b 7 (averagedFee (routeOf k b) d)
      (Wide.History2754.Witness.maskedExit (Event.width k) d V ((takeChanges (b.2,false)).1 7)) where
  low := by
    intro i a
    unfold averagedFee
    apply sum_nonneg
    intro m _
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro y _
    rw [realWord]
    split
    · exact mul_nonneg (nonnegAvg _) (averagedNN ..)
    exact le_rfl
  high _ _ := le_max_left _ _
  transfer := by
    intro i S M g hp old
    have hu := widthOK k
    have hw : ((routeOf k b).site 0).val < Event.width k := b.1.isLt
    have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))
    simp only [averagedFee,Wide.History2754.Witness.maskedExit,Paired.corrected]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (prod_nonneg fun j _ => nz j))
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro m hm
    exact Wide.History2754.fundedMask hu hw 7 m (Partial.due i d m) defer safeDefer
      (averagedNN (routeOf k b) d m) (nn m) (next m) S M g hp old

theorem averagedReplay (nn : ∀ m g r,0 ≤ V m g r)
    (next : ∀ b : Core k,∀ m,FundedBridge (routeOf k) Prod.fst (routeOf k b) 7 defer
      (averaged (routeOf k b) d m) (V m)) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k *
      Wide.History2754.Witness.maskedRaw (Event.width k) d V := by
  let u := Event.width k
  let U : Coin → Cut.Bill (Fin n) := fun x => Wide.History2754.Witness.maskedExit u d V (x.1 7)
  let f (x : Coin) := Paired.normalized u false (Cut.owner u 7 x (U x))
  have v (bit : Bool) : occurrenceCost (deepAt (28+d.val)) k n ≤
      Load.unitCap k * avg (fun z : Core k => f (takeChanges (z.2,bit))) := by
    refine (averagedTicket k n d).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    apply avgMono
    intro z
    exact Cut.rootCost (by decide : 7≤11) (outerOffer k n d V z nn (next z)) bit (U (takeChanges (z.2,bit)))
      (by intro j g _;simp only [U,u,Wide.History2754.Witness.maskedExit,Paired.corrected,le_refl])
  have y := avgMono v
  rw [avgConst,avgTimes,globalCoins] at y
  exact y.trans (mul_le_mul_of_nonneg_left (Cut.combineRoot
    (Wide.History2754.table u 7 (Wide.History2754.Witness.maskedExit u d V)) (by decide)) (Load.capPos _))

#print axioms averagedReplay
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
