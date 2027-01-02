import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet440 := gatherRead (eval% gatherCached 16 2 4 0)
def packet441 := gatherRead (eval% gatherCached 16 2 4 1)
def packet442 := gatherRead (eval% gatherCached 16 2 4 2)
theorem packet440_ok := okG 16 2 4 0 packet440
theorem packet441_ok := okG 16 2 4 1 packet441
theorem packet442_ok := okG 16 2 4 2 packet442
end Alias29.PairLite
