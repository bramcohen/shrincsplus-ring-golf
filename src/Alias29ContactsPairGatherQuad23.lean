import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet230 := gatherRead (eval% gatherData 32 1 3 0)
def packet231 := gatherRead (eval% gatherData 32 1 3 1)
def packet232 := gatherRead (eval% gatherData 32 1 3 2)
def packet233 := gatherRead (eval% gatherData 32 1 3 3)
theorem packet230_ok := okG 32 1 3 0 packet230
theorem packet231_ok := okG 32 1 3 1 packet231
theorem packet232_ok := okG 32 1 3 2 packet232
theorem packet233_ok := okG 32 1 3 3 packet233
end Alias29.PairLite
