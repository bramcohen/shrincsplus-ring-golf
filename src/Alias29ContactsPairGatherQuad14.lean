import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet140 := gatherRead (eval% gatherData 16 1 4 0)
def packet141 := gatherRead (eval% gatherData 16 1 4 1)
def packet142 := gatherRead (eval% gatherData 16 1 4 2)
theorem packet140_ok := okG 16 1 4 0 packet140
theorem packet141_ok := okG 16 1 4 1 packet141
theorem packet142_ok := okG 16 1 4 2 packet142
end Alias29.PairLite
