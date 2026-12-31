import Alias29Gate
namespace Alias29.SearchCost
open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage Alt131
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
noncomputable section
def offer (i t : ℕ) := gate (layer i) t (range (NX (layer i)))
end
end Alias29.SearchCost
