import Uniform2754IncompletePrefixEndpoint
import Uniform2754IncompletePrefixRankOrder
import Uniform2754IncompletePrefixSiteCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def finalSpots (o : Outline) : List Spot :=
  (List.range o.pattern.degree).map (endpoint o)

theorem finalSpotsEq (d : ↥(catalog j k L q)) :
    finalSpots (outline (plan d)) = (plain d).old.map (lastSpot d) := by
  change (List.range (plan d).pattern.degree).map (endpoint (outline (plan d))) = _
  rw [←rankOrder d,List.map_map]
  exact List.map_congr_left fun _ h => endpointEq d h

def shapeOf (o : Outline) (L h : ℕ) : Grouped.Shape :=
  ⟨h,L,o.start,o.pattern.route⟩

theorem shapeOfEq (d : ↥(catalog j k L q)) (h : ℕ) :
    shapeOf (outline (plan d)) L h = siteShape d h := by
  rfl

#print axioms finalSpotsEq
#print axioms shapeOfEq
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
