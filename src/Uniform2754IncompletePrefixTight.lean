import Uniform2754IncompletePrefixReturnCode
import Uniform2754IncompleteEdges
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

def clipped (l : List Spot) (s : Finset Spot) :=
  (1/2:ℚ)^(returnCode l s).bits ≤
    (∏ z ∈ l.toFinset \ s, GapEdges.sourcePrice z) * ∏ z ∈ s, GapEdges.aliasFee z

theorem clipSeen {xs : OrbitLimits.Demand q} (ok : GapEdges.Regular xs) :
    clipped (xs.map Cover.forget) (GapEdges.seen xs) := by
  rw [clipped,←returnCodeEq ok,←ok.firsts,prod_image ok.headInj]
  exact ok.tightCost

#print axioms clipSeen
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
