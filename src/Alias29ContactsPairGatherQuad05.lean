import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet050 := gatherRead (eval% gatherData 16 0 5 0)
def packet051 := gatherRead (eval% gatherData 16 0 5 1)
theorem packet050_ok : ∀ i o : Bool, agrees 16 0 5 0 i o (packet050 i o) :=
  okG 16 0 5 0 packet050
theorem packet051_ok : ∀ i o : Bool, agrees 16 0 5 1 i o (packet051 i o) :=
  okG 16 0 5 1 packet051
end Alias29.PairLite
