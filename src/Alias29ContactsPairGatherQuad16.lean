import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet160 := gatherRead (eval% gatherData 16 1 6 0)
theorem packet160_ok := okG 16 1 6 0 packet160
end Alias29.PairLite
