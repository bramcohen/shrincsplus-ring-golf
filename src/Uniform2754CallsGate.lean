import Uniform2754CallsOffers
import Alias29RootMiss
namespace Uniform2754.Calls
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Node Ans merkleNodeOf rsd)
open Alias29.SearchCost Alt131
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
structure Request where
 t : ℕ
 s : Finset ℕ
 carry : t < CT 0
 range : ∀ n ∈ s, n < NX 0
 count : s.card = NS 0
def Request.good (r : Request) := gate 0 r.t r.s
def Request.anyOffer (r : Request) := offer 4 r.t
variable (r : Request) {w : Width}
end
end Uniform2754.Calls
