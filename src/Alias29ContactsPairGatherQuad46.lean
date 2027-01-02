import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet460 := gatherRead (eval% gatherCached 16 2 6 0)
theorem packet460_ok := okG 16 2 6 0 packet460
end Alias29.PairLite
