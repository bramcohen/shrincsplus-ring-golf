import Uniform2754U5
namespace Uniform2753.Service.Fee.U5
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
def J : Jn := ⟨7,9667,419765139988260675872122668569799533130,292594720754573,292594720754598,18446741787813578987,18446744073727680593,20429535542936855799,24243761860386283942⟩
theorem root : rtU 18446798701602677371 18446798701602677395 J (full 200 Uniform2754.U5.v1) (full 200 Uniform2754.U5.v1) = true := by decide +kernel
theorem fee : (J.R + 2^40+1)*10^10 ≤ pwL 18446798701602677371 16 34475 * 11867019031 := by decide +kernel
#print axioms root
#print axioms fee
end Uniform2753.Service.Fee.U5
