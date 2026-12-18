import Uniform2754OrdinaryHistoryProbePickActual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness
variable (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (U : Finset H)
  (k : Fin 4) (x : Row H 8) (rule : Rules) (n : ℕ)


variable {D : Type} [Fintype D] (lateRule : Rules) (fuel : ℕ)
  (ds : List (Fin 4)) (nodup : ds.Nodup) (f : Job D H)


include nodup in
theorem menusBound (K : Chart → Chart → ℚ)
    (cost : ∀ A B,respects A (offered (fun _ => 8) (earlySlots m k ds)) →
      respects B (offered ceilingDepth (fineSlots b x)) →
      (∑ y : Named D A.D B.D r b,packet r b A B f y) ≤ K A B) :
    physicalMenus q z r b m k x rule n lateRule fuel ds f ≤
    beginQuote q z r m k rule n ds (fun A => quoteFine q z b x lateRule fuel (K A)) := by
  rw [actualMenus _ _ _ _ _ _ _ _ _ _ _ _ nodup]
  apply (beginOK q z r m k rule n ds nodup).mono
  intro A hA
  apply (fineOK q z b x lateRule fuel).mono
  exact fun B hB => cost A B hA hB

#print axioms menusBound
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
