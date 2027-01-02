import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet030 := gatherRead (eval% gatherData 16 0 3 0)
def packet031 := gatherRead (eval% gatherData 16 0 3 1)
def packet032 := gatherRead (eval% gatherData 16 0 3 2)
def packet033 := gatherRead (eval% gatherData 16 0 3 3)
theorem packet030_ok := okG 16 0 3 0 packet030
theorem packet031_ok := okG 16 0 3 1 packet031
theorem packet032_ok := okG 16 0 3 2 packet032
theorem packet033_ok := okG 16 0 3 3 packet033
end Alias29.PairLite
