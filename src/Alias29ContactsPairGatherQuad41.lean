import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet410 := gatherRead (eval% gatherCached 16 2 1 0)
def packet411 := gatherRead (eval% gatherCached 16 2 1 1)
def packet412 := gatherRead (eval% gatherCached 16 2 1 2)
def packet413 := gatherRead (eval% gatherCached 16 2 1 3)
def packet414 := gatherRead (eval% gatherCached 16 2 1 4)
def packet415 := gatherRead (eval% gatherCached 16 2 1 5)
theorem packet410_ok : ∀ i o : Bool, agrees 16 2 1 0 i o (packet410 i o) :=
  okG 16 2 1 0 packet410
theorem packet411_ok : ∀ i o : Bool, agrees 16 2 1 1 i o (packet411 i o) :=
  okG 16 2 1 1 packet411
theorem packet412_ok : ∀ i o : Bool, agrees 16 2 1 2 i o (packet412 i o) :=
  okG 16 2 1 2 packet412
theorem packet413_ok : ∀ i o : Bool, agrees 16 2 1 3 i o (packet413 i o) :=
  okG 16 2 1 3 packet413
theorem packet414_ok : ∀ i o : Bool, agrees 16 2 1 4 i o (packet414 i o) :=
  okG 16 2 1 4 packet414
theorem packet415_ok : ∀ i o : Bool, agrees 16 2 1 5 i o (packet415 i o) :=
  okG 16 2 1 5 packet415
end Alias29.PairLite
