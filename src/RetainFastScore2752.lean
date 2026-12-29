import RetainMerged2752
import RetainTables2752

namespace RetainPacked2752
open RetainBatch2752
set_option autoImplicit false

def fastPlan (s : Config) : Plan Output :=
  ⟨stateIndex, 27, stageUnit s.u s.q, fun b xs =>
    merged s.u b s.q xs (youngList s.u b s.q (mass s (b-1)))⟩

def fastPrice (s : Config) (ledger : List (List Nat)) (T : Tables) :=
  lastPrice s.u s.q (lanePrice s.q (priceTables s.q ledger T))

def fastScore (s : Config) (ledger : List (List Nat)) (T : Tables) :=
  let F := fastPrice s ledger T
  initial s (F true) + value (priceAt (F false)) (replay (fastPlan s) 7)

end RetainPacked2752
