import RetainCached2752
import RetainFactored2752

namespace RetainPacked2752.Products
open RetainBatch2752
set_option autoImplicit false

def factoredScore (s : Config) (ledger : List (List Nat)) (T : Tables) :=
  let F := lastPrice s.u s.q (lanePrice s.q (factored s.q ledger T))
  initial s (F true) + value (priceAt (F false)) (replay (cachedPlan s) 7)

end RetainPacked2752.Products
