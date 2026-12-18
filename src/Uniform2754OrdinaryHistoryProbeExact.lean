import Uniform2754OrdinaryHistoryProbeAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (j : ℕ) (r : Ticket)
def sparsePrice (s : Screen j) (n : ℕ) :=
  ∑ b,∑ T ∈ (s.U b).powerset,
    (-1:ℚ)^T.card *
      (avg (fun x => tableStep k r (batchAtoms k j r b T) 11 (startVertex k x)))^n

theorem priceEval (s : Screen j) (n : ℕ) (hj : j<44) :
    (screened k j r s).quote n (screened k j r s).empty = sparsePrice k j r s n := by
  rw [screenStart _ _ _ _ _ hj]
  apply sum_congr rfl
  intro b _
  rw [signedSweep]
  apply sum_congr rfl
  intro T hT
  have h : ∀ q ∈ T,selected j b q :=
    fun q hq => s.need b q (mem_powerset.mp hT hq)
  rw [signedRow,avoidProduct k r j b T hj h,dpPrice]

theorem priceExact (n : ℕ) (hj : j<44) :
    probeOrdinary k j r n = sparsePrice k j r (completeScreen j) n := by
  rw [←priceEval k j r _ n hj]
  have e := fullProjection k j r hj n (fun _ => False)
  rw [billFrom,startStage] at e
  simpa only [probeOrdinary,screened,completeScreen,if_pos hj] using e

theorem trueCharge (n : ℕ) (hj : j<44) :
    occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun r => sparsePrice k j r (completeScreen j) n) := by
  rw [expandOrdinary]
  simp_rw [priceExact k j _ n hj]

#print axioms trueCharge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
