import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet250 := gatherRead (eval% gatherData 32 1 5 0)
def packet251 := gatherRead (eval% gatherData 32 1 5 1)
theorem packet250_ok : ∀ i o : Bool, agrees 32 1 5 0 i o (packet250 i o) :=
  okG 32 1 5 0 packet250
theorem packet251_ok : ∀ i o : Bool, agrees 32 1 5 1 i o (packet251 i o) :=
  okG 32 1 5 1 packet251
end Alias29.PairLite
