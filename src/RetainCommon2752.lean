import RetainFactoredScore2752

namespace RetainPacked2752.Products
open RetainBatch2752
set_option autoImplicit false

def multiplier (u q : Nat) : Nat → Nat
  | 0 => 1
  | b+1 => if b = 0 then 1 else multiplier u q b * stageUnit u q b

def inject (s : Config) (b : Nat) (xs : Batch Output) :=
  cachedMerged s.u b s.q xs
    (RetainBatch2752.scale (multiplier s.u s.q b) (youngList s.u b s.q (mass s (b-1))))

def common (s : Config) : Nat → Batch Output
  | 0 => []
  | b+1 => if b = 0 then [] else radix stateIndex 27 (inject s b (common s b))

def commonScore (s : Config) (ledger : List (List Nat)) (T : Tables) :=
  let F := lastPrice s.u s.q (lanePrice s.q (factored s.q ledger T))
  multiplier s.u s.q 7 * initial s (F true) + value (priceAt (F false)) (common s 7)

end RetainPacked2752.Products
