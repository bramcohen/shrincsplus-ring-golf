import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet350 := gatherRead (eval% gatherCached 64 1 5 0)
def packet351 := gatherRead (eval% gatherCached 64 1 5 1)
theorem packet350_ok : ∀ i o : Bool, agrees 64 1 5 0 i o (packet350 i o) :=
  okG 64 1 5 0 packet350
theorem packet351_ok : ∀ i o : Bool, agrees 64 1 5 1 i o (packet351 i o) :=
  okG 64 1 5 1 packet351
end Alias29.PairLite
