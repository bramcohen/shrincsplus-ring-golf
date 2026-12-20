import Uniform2754HighSourceOrderedEventOrdCellRoutes
import Uniform2754HighSourceOrderedEventOrdWindowRun
import Uniform2754HighSourceOrderedEventOrdWindowPadding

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
  (Replay Population accumulated exitChecks)

structure Coordinate (q : ℕ) where
  T : Replay
  G : ℕ → Population q → ℚ

namespace Coordinate
variable (C : Coordinate n) (k : Fin 3) (m : Fin 9)

def cost : ℚ :=
  avg (fun z => accumulated k C.T.rule 0 C.T.first z * C.G C.T.first z)

/-- The guard comparison is on the final history. The marker
comparison is needed only in the scheduled window. -/
structure Realization : Prop where
  markers : C.T.Markers k n (m.val+3) C.G
  suffix : C.T.Suffix k n C.G
  guard : exitChecks k n C.T.V 11 (C.G 11)

structure Numeric : Prop where
  rows : C.T.Checks k n (m.val+3)
  nonneg : 0 ≤ C.T.amount k n

theorem bound (hp : C.Realization k m) (hn : C.Numeric k m) :
    C.cost k ≤ C.T.amount k n :=
  C.T.price k n (m.val+3) hn.rows
    (fun b hl hr => (C.T.row b).padding k b n (m.val+3) (hn.rows.middleRows b hl hr))
    C.G hp.markers hp.suffix hp.guard

#print axioms bound
end Coordinate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
