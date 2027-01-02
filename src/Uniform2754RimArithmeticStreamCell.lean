import Uniform2754RimArithmeticStream
import Uniform2754RimArithmeticScaleJobInterface2752
import Uniform2754RimArithmeticCubic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

def cubicJobs := literalJobs
def interval := batch cubicJobs cheapWork

theorem cubic_length : cubicJobs.length = 456 := by decide +kernel

theorem cubic_interval : interval 0 456 = later (0,0) 0 3 := by
  have e := all_batches bank5 bank3 56 threeCache.val (0,0) 0 3 456 (le_of_eq
    ((congrArg List.length literalJobs_eq).trans cubic_length))
  rw [literalJobs_eq,← cheapWork_eq] at e
  exact e.trans (congrArg (fun T => block [5,4,3,2] 56 T (0,0) 0 3) threeCache.property)

theorem interval_join (i n m : ℕ) {a b : ℤ}
    (h : interval i n = a) (k : interval (i+n) m = b) : interval i (n+m) = a+b :=
  (batch_add _ _ i n m).trans (congrArg₂ (· + ·) h k)

#print axioms cubic_interval
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
