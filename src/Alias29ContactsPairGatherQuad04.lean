import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet040 := gatherRead (eval% gatherData 16 0 4 0)
def packet041 := gatherRead (eval% gatherData 16 0 4 1)
def packet042 := gatherRead (eval% gatherData 16 0 4 2)
theorem packet040_ok := okG 16 0 4 0 packet040
theorem packet041_ok := okG 16 0 4 1 packet041
theorem packet042_ok := okG 16 0 4 2 packet042
end Alias29.PairLite
