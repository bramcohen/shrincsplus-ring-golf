import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet530 := gatherRead (eval% gatherCached 16 9 3 0)
def packet531 := gatherRead (eval% gatherCached 16 9 3 1)
def packet532 := gatherRead (eval% gatherCached 16 9 3 2)
def packet533 := gatherRead (eval% gatherCached 16 9 3 3)
theorem packet530_ok : ∀ i o : Bool, agrees 16 9 3 0 i o (packet530 i o) :=
  okG 16 9 3 0 packet530
theorem packet531_ok : ∀ i o : Bool, agrees 16 9 3 1 i o (packet531 i o) :=
  okG 16 9 3 1 packet531
theorem packet532_ok : ∀ i o : Bool, agrees 16 9 3 2 i o (packet532 i o) :=
  okG 16 9 3 2 packet532
theorem packet533_ok : ∀ i o : Bool, agrees 16 9 3 3 i o (packet533 i o) :=
  okG 16 9 3 3 packet533
end Alias29.PairLite
