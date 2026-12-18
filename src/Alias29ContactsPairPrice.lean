import Alias29ContactsPairAverage
import Alias29ContactsPairOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths PhysicalRanks Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10800

variable (k : Fin 3) (n : ℕ) (seen : Bool)
theorem unfoldSample (a : Bucket n) :
    avg (fun x => Masks.ind (branch seen k n a x)) =
      avg (fun z => sampleMean k seen z a) := by
  rw [avgCongr (draw k),avgProd]
  apply congrArg avg
  funext z
  rw [avgProd,sampleMean]
  apply congrArg avg
  funext v
  rw [avgProd]

theorem occurrenceBound {mark : Marks (Fin n)} {Q : Core k → Quotes (Fin n)}
    (q : ∀ z, QuoteBound (Event.width k) (routeOf k z) mark (Q z)) :
    occurrenceCost shallow k n + (if seen then occurrenceCost directHit k n else 0) ≤
    Load.unitCap k * avg (fun z => numerator (Event.width k) seen (Q z) /
       (Event.width k:ℚ)^n) := by
  rw [←branchPrice,occurrenceCost]
  simp_rw [unfoldSample k n seen]
  rw [avgTimes,swapAvg]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro z
  refine (fixedPrice k seen z n).trans ?_
  simpa only [Fintype.card_fin] using
    rootMean (routeOf k) Prod.fst (routeOf k z) (widthOK k) z.1.isLt (canonical k) (coreSize k)
      seen (q z)

#print axioms occurrenceBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
