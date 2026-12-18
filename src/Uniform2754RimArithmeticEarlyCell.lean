import Uniform2754RimArithmeticEarlyCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxRecDepth 18000
set_option maxHeartbeats 500000

def earlierCache : Moments :=
  patch (patch (patch core (0,0) 3 0x5d2a5e7ee51220133f106d11fbd31817903ea58bc850860b06217f42215c8098eec918ea674e214685f87c3da8a407efab26a01a2fdd09cea71a4355f0fd18bcd8ccfe8da98b0c0395de3014a6cc80c23bdcdcf687de82f9aa88342e397d1ce2a487cbe7b6cb35ee38109e9836efe75ac70a68b0d379dcd0fe20398ba332fab44083e46611287bdb9db07303a6aefacf58b1d24ca266dc5f72eb145308c0f50e24147d121866c3769141055e79efb5c314665cc0eab4836b0a94862c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (0,1) 2 0x0)
    (1,0) 2 0x0

def earlyInterval := batch earlyJobs (earlyWork earlierCache)

theorem early_join (i n m : ℕ) {a b : ℤ}
    (h : earlyInterval i n = a) (k : earlyInterval (i+n) m = b) : earlyInterval i (n+m) = a+b :=
  (batch_add _ _ i n m).trans (congrArg₂ (· + ·) h k)

#print axioms early_join
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
