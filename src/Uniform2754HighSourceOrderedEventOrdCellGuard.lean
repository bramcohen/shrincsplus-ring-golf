import Uniform2754HighSourceOrderedEventOrdGuardBound
import Uniform2754HighSourceOrderedEventOrdCellCoordinate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

open Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Reentry.Uniform2754.HighSource.EventObl.VisitBound.EndPrice

namespace Coordinate
variable (C : Coordinate n) (k : Fin 3) (m : Fin 9)

theorem realize (hm : C.T.Markers k n (m.val+3) C.G)
    (hs : C.T.Suffix k n C.G) (hg : ∀ w, C.G 11 w ≤ guardPay k w)
    (hv : ∀ i ≤ 16, guardRow n i ≤ C.T.V 11 i) : C.Realization k m := by
  refine ⟨hm, hs, ?_⟩
  intro z
  exact (weight_le_on _ _ _ (fun w _ => hg w)).trans (guard_exit k n C.T.V hv z)

#print axioms realize
end Coordinate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
