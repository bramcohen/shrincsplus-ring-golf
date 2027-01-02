import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet560 := gatherRead (eval% gatherCached 16 9 6 0)
theorem packet560_ok := okG 16 9 6 0 packet560
end Alias29.PairLite
