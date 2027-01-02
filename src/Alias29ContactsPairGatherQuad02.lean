import ShrinkGather2752
namespace Alias29.PairLite
set_option maxHeartbeats 600000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet020 := gatherRead (eval% gatherData 16 0 2 0)
def packet021 := gatherRead (eval% gatherData 16 0 2 1)
def packet022 := gatherRead (eval% gatherData 16 0 2 2)
def packet023 := gatherRead (eval% gatherData 16 0 2 3)
def packet024 := gatherRead (eval% gatherData 16 0 2 4)
theorem packet020_ok := okG 16 0 2 0 packet020
theorem packet021_ok := okG 16 0 2 1 packet021
theorem packet022_ok := okG 16 0 2 2 packet022
theorem packet023_ok := okG 16 0 2 3 packet023
theorem packet024_ok := okG 16 0 2 4 packet024
end Alias29.PairLite
