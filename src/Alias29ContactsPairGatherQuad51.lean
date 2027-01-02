import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet510 := gatherRead (eval% gatherCached 16 9 1 0)
def packet511 := gatherRead (eval% gatherCached 16 9 1 1)
def packet512 := gatherRead (eval% gatherCached 16 9 1 2)
def packet513 := gatherRead (eval% gatherCached 16 9 1 3)
def packet514 := gatherRead (eval% gatherCached 16 9 1 4)
def packet515 := gatherRead (eval% gatherCached 16 9 1 5)
theorem packet510_ok : ∀ i o : Bool, agrees 16 9 1 0 i o (packet510 i o) :=
  okG 16 9 1 0 packet510
theorem packet511_ok : ∀ i o : Bool, agrees 16 9 1 1 i o (packet511 i o) :=
  okG 16 9 1 1 packet511
theorem packet512_ok : ∀ i o : Bool, agrees 16 9 1 2 i o (packet512 i o) :=
  okG 16 9 1 2 packet512
theorem packet513_ok : ∀ i o : Bool, agrees 16 9 1 3 i o (packet513 i o) :=
  okG 16 9 1 3 packet513
theorem packet514_ok : ∀ i o : Bool, agrees 16 9 1 4 i o (packet514 i o) :=
  okG 16 9 1 4 packet514
theorem packet515_ok : ∀ i o : Bool, agrees 16 9 1 5 i o (packet515 i o) :=
  okG 16 9 1 5 packet515
end Alias29.PairLite
