import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet450 := gatherRead (eval% gatherCached 16 2 5 0)
def packet451 := gatherRead (eval% gatherCached 16 2 5 1)
theorem packet450_ok := okG 16 2 5 0 packet450
theorem packet451_ok := okG 16 2 5 1 packet451
end Alias29.PairLite
