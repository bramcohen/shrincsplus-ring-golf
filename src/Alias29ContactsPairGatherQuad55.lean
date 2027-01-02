import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet550 := gatherRead (eval% gatherCached 16 9 5 0)
def packet551 := gatherRead (eval% gatherCached 16 9 5 1)
theorem packet550_ok := okG 16 9 5 0 packet550
theorem packet551_ok := okG 16 9 5 1 packet551
end Alias29.PairLite
