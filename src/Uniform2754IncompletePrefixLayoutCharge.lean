import Uniform2754IncompletePrefixPhysicalRows
import Uniform2754IncompletePrefixTarget
import Uniform2754IncompletePrefixPlanBill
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

namespace Stem.Layout

def price (u : Plan) : ℚ := 2 * (1/2:ℚ)^u.pattern.bits

theorem priceNN (u : Plan) : 0 ≤ price u := by unfold price; positivity

theorem layoutCharge (hn : 0 < q) (early : j.val < 34) (d : ↥(catalog j k L q)) :
    probability (population d) ≤ price (plan d) * charge (physicalRows j k hn d.val.first) d := by
  have lim := avgMono (fun x : Ticket => sliceBound j k x early d hn)
  rw [avgTimes] at lim
  rw [targetAverage,charge,rowSum j k hn d.val.first (fun r => ∏ a ∈ labels d, r a)]
  exact lim

#print axioms layoutCharge
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
