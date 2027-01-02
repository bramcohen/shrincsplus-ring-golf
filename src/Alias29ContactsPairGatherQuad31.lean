import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet310 := gatherRead (eval% gatherCached 64 1 1 0)
def packet311 := gatherRead (eval% gatherCached 64 1 1 1)
def packet312 := gatherRead (eval% gatherCached 64 1 1 2)
def packet313 := gatherRead (eval% gatherCached 64 1 1 3)
def packet314 := gatherRead (eval% gatherCached 64 1 1 4)
def packet315 := gatherRead (eval% gatherCached 64 1 1 5)
theorem packet310_ok : ∀ i o : Bool, agrees 64 1 1 0 i o (packet310 i o) :=
  okG 64 1 1 0 packet310
theorem packet311_ok : ∀ i o : Bool, agrees 64 1 1 1 i o (packet311 i o) :=
  okG 64 1 1 1 packet311
theorem packet312_ok : ∀ i o : Bool, agrees 64 1 1 2 i o (packet312 i o) :=
  okG 64 1 1 2 packet312
theorem packet313_ok : ∀ i o : Bool, agrees 64 1 1 3 i o (packet313 i o) :=
  okG 64 1 1 3 packet313
theorem packet314_ok : ∀ i o : Bool, agrees 64 1 1 4 i o (packet314 i o) :=
  okG 64 1 1 4 packet314
theorem packet315_ok : ∀ i o : Bool, agrees 64 1 1 5 i o (packet315 i o) :=
  okG 64 1 1 5 packet315
end Alias29.PairLite
