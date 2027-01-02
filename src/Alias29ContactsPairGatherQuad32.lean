import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet320 := gatherRead (eval% gatherCached 64 1 2 0)
def packet321 := gatherRead (eval% gatherCached 64 1 2 1)
def packet322 := gatherRead (eval% gatherCached 64 1 2 2)
def packet323 := gatherRead (eval% gatherCached 64 1 2 3)
def packet324 := gatherRead (eval% gatherCached 64 1 2 4)
theorem packet320_ok : ∀ i o : Bool, agrees 64 1 2 0 i o (packet320 i o) :=
  okG 64 1 2 0 packet320
theorem packet321_ok : ∀ i o : Bool, agrees 64 1 2 1 i o (packet321 i o) :=
  okG 64 1 2 1 packet321
theorem packet322_ok : ∀ i o : Bool, agrees 64 1 2 2 i o (packet322 i o) :=
  okG 64 1 2 2 packet322
theorem packet323_ok : ∀ i o : Bool, agrees 64 1 2 3 i o (packet323 i o) :=
  okG 64 1 2 3 packet323
theorem packet324_ok : ∀ i o : Bool, agrees 64 1 2 4 i o (packet324 i o) :=
  okG 64 1 2 4 packet324
end Alias29.PairLite
