import Uniform2754BlockCounts
namespace Uniform2754.Block
open _root_.Alias29.CDF
set_option maxHeartbeats 80000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1200000

theorem aloneNum : acc full 1445 = 5615 := by decide +kernel
theorem thirdNum : acc (exceptAt 2) 1445 = 176585 := by decide +kernel
theorem lastNum : acc (exceptAt 3) 1445 = 174821 := by decide +kernel
theorem mixedNum : acc (extra 2) 1445 = 64343129 := by decide +kernel
theorem partialNum : acc partialExit 1445 = 418147774 := by decide +kernel
#print axioms partialNum
#print axioms aloneNum
#print axioms thirdNum
#print axioms lastNum
#print axioms mixedNum
end Uniform2754.Block
