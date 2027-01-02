import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticEarlyCore
import Uniform2754RimArithmeticEndLaterSide
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
section
section
def earlierCache : Moments :=
  patch (patch (patch core (0,0) 3 0x5d2a5e7ee51220133f106d11fbd31817903ea58bc850860b06217f42215c8098eec918ea674e214685f87c3da8a407efab26a01a2fdd09cea71a4355f0fd18bcd8ccfe8da98b0c0395de3014a6cc80c23bdcdcf687de82f9aa88342e397d1ce2a487cbe7b6cb35ee38109e9836efe75ac70a68b0d379dcd0fe20398ba332fab44083e46611287bdb9db07303a6aefacf58b1d24ca266dc5f72eb145308c0f50e24147d121866c3769141055e79efb5c314665cc0eab4836b0a94862c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (0,1) 2 0x0)
    (1,0) 2 0x0

def earlyInterval := batch earlyJobs (earlyWork earlierCache)

theorem early_join (i n m : ℕ) {a b : ℤ}
    (h : earlyInterval i n = a) (k : earlyInterval (i+n) m = b) : earlyInterval i (n+m) = a+b :=
  (batch_add _ _ i n m).trans (congrArg₂ (· + ·) h k)

#print axioms early_join
end

private theorem step0 : earlyInterval 0 32 = (eval% earlyInterval 0 32) := by decide +kernel
private theorem step32 : earlyInterval 32 32 = (eval% earlyInterval 32 32) := by decide +kernel
private theorem step64 : earlyInterval 64 32 = (eval% earlyInterval 64 32) := by decide +kernel
private theorem step96 : earlyInterval 96 32 = (eval% earlyInterval 96 32) := by decide +kernel
private theorem step128 : earlyInterval 128 32 = (eval% earlyInterval 128 32) := by decide +kernel
private theorem step160 : earlyInterval 160 32 = (eval% earlyInterval 160 32) := by decide +kernel
private theorem step192 : earlyInterval 192 32 = (eval% earlyInterval 192 32) := by decide +kernel
private theorem step224 : earlyInterval 224 32 = (eval% earlyInterval 224 32) := by decide +kernel
private theorem step256 : earlyInterval 256 32 = (eval% earlyInterval 256 32) := by decide +kernel
private theorem step288 : earlyInterval 288 32 = (eval% earlyInterval 288 32) := by decide +kernel
private theorem step320 : earlyInterval 320 32 = (eval% earlyInterval 320 32) := by decide +kernel
private theorem step352 : earlyInterval 352 32 = (eval% earlyInterval 352 32) := by decide +kernel
private theorem step384 : earlyInterval 384 32 = (eval% earlyInterval 384 32) := by decide +kernel
private theorem step416 : earlyInterval 416 32 = (eval% earlyInterval 416 32) := by decide +kernel
private theorem step448 : earlyInterval 448 8 = (eval% earlyInterval 448 8) := by decide +kernel

theorem early_checked : earlyInterval 0 456 = (get (lookup candidate78 0) 3 : ℤ) := by
  have h := early_join 0 448 8 (early_join 0 416 32 (early_join 0 384 32 (early_join 0 352 32 (early_join 0 320 32 (early_join 0 288 32 (early_join 0 256 32 (early_join 0 224 32 (early_join 0 192 32 (early_join 0 160 32 (early_join 0 128 32 (early_join 0 96 32 (early_join 0 64 32 (early_join 0 32 32 (step0) step32) step64) step96) step128) step160) step192) step224) step256) step288) step320) step352) step384) step416) step448
  exact h.trans (by decide +kernel)

#print axioms early_checked
end

theorem earlierCache_eq : earlierCache = later :=
  patch_eq (patch_eq (patch_eq core_eq later03) side02L) side02R

theorem numerator03 : numerator 0 3 = (get (lookup candidate78 0) 3 : ℤ) :=
  (early_sum earlierCache_eq).symm.trans early_checked

#print axioms numerator03
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
