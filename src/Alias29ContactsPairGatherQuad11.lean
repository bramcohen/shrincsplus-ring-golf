import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet110 := gatherRead (eval% gatherData 16 1 1 0)
def packet111 := gatherRead (eval% gatherData 16 1 1 1)
def packet112 := gatherRead (eval% gatherData 16 1 1 2)
def packet113 := gatherRead (eval% gatherData 16 1 1 3)
def packet114 := gatherRead (eval% gatherData 16 1 1 4)
def packet115 := gatherRead (eval% gatherData 16 1 1 5)
theorem packet110_ok := okG 16 1 1 0 packet110
theorem packet111_ok := okG 16 1 1 1 packet111
theorem packet112_ok := okG 16 1 1 2 packet112
theorem packet113_ok := okG 16 1 1 3 packet113
theorem packet114_ok := okG 16 1 1 4 packet114
theorem packet115_ok := okG 16 1 1 5 packet115
end Alias29.PairLite
