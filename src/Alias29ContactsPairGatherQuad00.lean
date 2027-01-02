import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet000 := gatherRead (eval% gatherCached 16 0 0 0)
def packet001 := gatherRead (eval% gatherCached 16 0 0 1)
def packet002 := gatherRead (eval% gatherCached 16 0 0 2)
def packet003 := gatherRead (eval% gatherCached 16 0 0 3)
def packet004 := gatherRead (eval% gatherCached 16 0 0 4)
def packet005 := gatherRead (eval% gatherCached 16 0 0 5)
def packet006 := gatherRead (eval% gatherCached 16 0 0 6)
theorem packet000_ok : ∀ i o : Bool, agrees 16 0 0 0 i o (packet000 i o) :=
  okG 16 0 0 0 packet000
theorem packet001_ok : ∀ i o : Bool, agrees 16 0 0 1 i o (packet001 i o) :=
  okG 16 0 0 1 packet001
theorem packet002_ok : ∀ i o : Bool, agrees 16 0 0 2 i o (packet002 i o) :=
  okG 16 0 0 2 packet002
theorem packet003_ok : ∀ i o : Bool, agrees 16 0 0 3 i o (packet003 i o) :=
  okG 16 0 0 3 packet003
theorem packet004_ok : ∀ i o : Bool, agrees 16 0 0 4 i o (packet004 i o) :=
  okG 16 0 0 4 packet004
theorem packet005_ok : ∀ i o : Bool, agrees 16 0 0 5 i o (packet005 i o) :=
  okG 16 0 0 5 packet005
theorem packet006_ok : ∀ i o : Bool, agrees 16 0 0 6 i o (packet006 i o) :=
  okG 16 0 0 6 packet006
end Alias29.PairLite
