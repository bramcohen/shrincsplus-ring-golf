import Uniform2754OrdinaryHistoryProbePickTop
import Uniform2754OrdinaryHistoryEvidenceReplay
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
open PhysicalRanks Wide.History2754 Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

theorem averagedNN (w : Path) (d : Fin 4) (m : Paired.Mask) (a : H → Path) :
    0 ≤ averaged w d m a := by
  unfold averaged mean2 Reentry.avg
  refine div_nonneg (sum_nonneg fun y _ => div_nonneg (sum_nonneg fun z _ => ?_)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact Wide.History2754.Witness.verifiedNN ..

theorem averagedTicket (k : Fin 3) (n : ℕ) (d : Fin 4) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k *
    avg (fun z : Core k => avg (fun a : Fin n → Core k =>
      Cut.priceTo (routeOf k z) 7 (averagedFee (routeOf k z) d) 7 false (routeOf k ∘ a))) := by
  let F (w : Path) := avg (fun a : Fin n → Core k => Cut.priceTo w 7
    (Wide.History2754.Witness.maskedFee d w) 7 false (routeOf k ∘ a))
  have h : occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k * avg (fun z : Core k => F (routeOf k z)) :=
    Cut.ticketBound k n 7 (28+d.val) (by omega) (by omega) (deepAt (28+d.val)) (fun _ _ h=>h)
      _ _ (fun z => Wide.History2754.Witness.maskedResidual d (routeOf k z))
      (Wide.History2754.Witness.maskedPoint k d)
  rw [refreshTail k F] at h
  refine h.trans_eq ?_
  apply congrArg (Load.unitCap k * ·)
  apply congrArg Reentry.avg
  funext z
  unfold F
  rw [meanSwitch]
  apply congrArg Reentry.avg
  funext a
  exact throughPrice ..

#print axioms averagedTicket
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
