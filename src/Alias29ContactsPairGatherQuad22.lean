import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet220 := gatherRead (eval% gatherData 32 1 2 0)
def packet221 := gatherRead (eval% gatherData 32 1 2 1)
def packet222 := gatherRead (eval% gatherData 32 1 2 2)
def packet223 := gatherRead (eval% gatherData 32 1 2 3)
def packet224 := gatherRead (eval% gatherData 32 1 2 4)
theorem packet220_ok : ∀ i o : Bool, agrees 32 1 2 0 i o (packet220 i o) :=
  okG 32 1 2 0 packet220
theorem packet221_ok : ∀ i o : Bool, agrees 32 1 2 1 i o (packet221 i o) :=
  okG 32 1 2 1 packet221
theorem packet222_ok : ∀ i o : Bool, agrees 32 1 2 2 i o (packet222 i o) :=
  okG 32 1 2 2 packet222
theorem packet223_ok : ∀ i o : Bool, agrees 32 1 2 3 i o (packet223 i o) :=
  okG 32 1 2 3 packet223
theorem packet224_ok : ∀ i o : Bool, agrees 32 1 2 4 i o (packet224 i o) :=
  okG 32 1 2 4 packet224
end Alias29.PairLite
