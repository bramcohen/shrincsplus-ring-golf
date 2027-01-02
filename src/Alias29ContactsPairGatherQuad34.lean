import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet340 := gatherRead (eval% gatherCached 64 1 4 0)
def packet341 := gatherRead (eval% gatherCached 64 1 4 1)
def packet342 := gatherRead (eval% gatherCached 64 1 4 2)
theorem packet340_ok := okG 64 1 4 0 packet340
theorem packet341_ok := okG 64 1 4 1 packet341
theorem packet342_ok := okG 64 1 4 2 packet342
end Alias29.PairLite
