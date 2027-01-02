import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet360 := gatherRead (eval% gatherCached 64 1 6 0)
theorem packet360_ok := okG 64 1 6 0 packet360
end Alias29.PairLite
