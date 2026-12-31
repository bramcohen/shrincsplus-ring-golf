import Uniform2752RadiusTickets
import Uniform2752WarmTickets
import Uniform2752WalkGuardGrid
import Uniform2754ChainWarmProofTraceEndTotal
import Uniform2754ChainWarmProofTraceCube16B8
import Uniform2754ChainWarmProofTraceReady

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset
open Adjusted.Tight
open Bulk.Capped (grid validated)
open PhysicalSum.ChainRim.Temperature (Current)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace Adjusted.Tight.Bulk.Tickets

def values : GridInvoice.Values := GridInvoice.bill grid WarmCore.Cube16B8.data

theorem production_accepted (K : GridInvoice.WidthPolicy) :
    GridInvoice.Accepted grid K values :=
  GridInvoice.permitted validated WarmCore.Cube16B8.valid K

theorem production_tail (K : GridInvoice.WidthPolicy) :
    WarmTail 4 (adjustment 4 grid K values) :=
  grid_tail 4 le_rfl validated (production_accepted K)

#print axioms production_accepted
#print axioms production_tail

end Adjusted.Tight.Bulk.Tickets

namespace Radius.Reuse.Later.Walk2752.Source2752.Terminal

theorem production_retained (S : Thresholds)
    (score : ∀ t : Fin 28, 6 ≤ t.val+1 → ScoresAt (loadCuts S t) t)
    (now : Current) (K : Bulk.GridInvoice.WidthPolicy) :
    (∑ i : Fin 26, retainedAt i) ≤
      Bulk.GridInvoice.charge grid K Bulk.Tickets.values + 114847216979 / 10^9 + 123/1000 :=
  retained_tickets S (fun t _ => Reuse.check_grid S t) (fun t _ => Reuse.ready_grid S t)
    score now (Bulk.Tickets.production_accepted K)

#print axioms production_retained

end Radius.Reuse.Later.Walk2752.Source2752.Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
