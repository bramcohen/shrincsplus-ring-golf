import GatherCache2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet420 := gatherRead (eval% gatherCached 16 2 2 0)
def packet421 := gatherRead (eval% gatherCached 16 2 2 1)
def packet422 := gatherRead (eval% gatherCached 16 2 2 2)
def packet423 := gatherRead (eval% gatherCached 16 2 2 3)
def packet424 := gatherRead (eval% gatherCached 16 2 2 4)
theorem packet420_ok := okG 16 2 2 0 packet420
theorem packet421_ok := okG 16 2 2 1 packet421
theorem packet422_ok := okG 16 2 2 2 packet422
theorem packet423_ok := okG 16 2 2 3 packet423
theorem packet424_ok := okG 16 2 2 4 packet424
end Alias29.PairLite
