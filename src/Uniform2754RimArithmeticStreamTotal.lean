import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticStreamPart0N8
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

private theorem step8 : interval 8 32 = (eval% interval 8 32) := by decide +kernel
private theorem step40 : interval 40 32 = (eval% interval 40 32) := by decide +kernel
private theorem step72 : interval 72 32 = (eval% interval 72 32) := by decide +kernel
private theorem step104 : interval 104 32 = (eval% interval 104 32) := by decide +kernel
private theorem step136 : interval 136 32 = (eval% interval 136 32) := by decide +kernel
private theorem step168 : interval 168 32 = (eval% interval 168 32) := by decide +kernel
private theorem step200 : interval 200 32 = (eval% interval 200 32) := by decide +kernel
private theorem step232 : interval 232 32 = (eval% interval 232 32) := by decide +kernel
private theorem step264 : interval 264 32 = (eval% interval 264 32) := by decide +kernel
private theorem step296 : interval 296 32 = (eval% interval 296 32) := by decide +kernel
private theorem step328 : interval 328 32 = (eval% interval 328 32) := by decide +kernel
private theorem step360 : interval 360 32 = (eval% interval 360 32) := by decide +kernel
private theorem step392 : interval 392 32 = (eval% interval 392 32) := by decide +kernel
private theorem step424 : interval 424 32 = (eval% interval 424 32) := by decide +kernel

theorem later03 : later (0,0) 0 3 = 0x5d2a5e7ee51220133f106d11fbd31817903ea58bc850860b06217f42215c8098eec918ea674e214685f87c3da8a407efab26a01a2fdd09cea71a4355f0fd18bcd8ccfe8da98b0c0395de3014a6cc80c23bdcdcf687de82f9aa88342e397d1ce2a487cbe7b6cb35ee38109e9836efe75ac70a68b0d379dcd0fe20398ba332fab44083e46611287bdb9db07303a6aefacf58b1d24ca266dc5f72eb145308c0f50e24147d121866c3769141055e79efb5c314665cc0eab4836b0a94862c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have h := interval_join 0 424 32 (interval_join 0 392 32 (interval_join 0 360 32 (interval_join 0 328 32 (interval_join 0 296 32 (interval_join 0 264 32 (interval_join 0 232 32 (interval_join 0 200 32 (interval_join 0 168 32 (interval_join 0 136 32 (interval_join 0 104 32 (interval_join 0 72 32 (interval_join 0 40 32 (interval_join 0 8 32 (cubicPart0N8) step8) step40) step72) step104) step136) step168) step200) step232) step264) step296) step328) step360) step392) step424
  exact cubic_interval.symm.trans (h.trans (by decide +kernel))

#print axioms later03
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
