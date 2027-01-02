import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet240 := gatherRead (eval% gatherData 32 1 4 0)
def packet241 := gatherRead (eval% gatherData 32 1 4 1)
def packet242 := gatherRead (eval% gatherData 32 1 4 2)
theorem packet240_ok : ∀ i o : Bool, agrees 32 1 4 0 i o (packet240 i o) :=
  okG 32 1 4 0 packet240
theorem packet241_ok : ∀ i o : Bool, agrees 32 1 4 1 i o (packet241 i o) :=
  okG 32 1 4 1 packet241
theorem packet242_ok : ∀ i o : Bool, agrees 32 1 4 2 i o (packet242 i o) :=
  okG 32 1 4 2 packet242
end Alias29.PairLite
