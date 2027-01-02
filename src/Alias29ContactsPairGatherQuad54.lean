import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet540 := gatherRead (eval% gatherCached 16 9 4 0)
def packet541 := gatherRead (eval% gatherCached 16 9 4 1)
def packet542 := gatherRead (eval% gatherCached 16 9 4 2)
theorem packet540_ok := okG 16 9 4 0 packet540
theorem packet541_ok := okG 16 9 4 1 packet541
theorem packet542_ok := okG 16 9 4 2 packet542
end Alias29.PairLite
