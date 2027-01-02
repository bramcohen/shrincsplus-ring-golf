import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticReducedJoin
import Uniform2754RimArithmeticReducedBook
import Uniform2754RimArithmeticReducedFourth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
open Pool
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private theorem part0 : chunk book earlyJobs 179 fourth 1 3 0 96 = (eval% chunk book earlyJobs 179 fourth 1 3 0 96) := by decide +kernel
private theorem part96 : chunk book earlyJobs 179 fourth 1 3 96 96 = (eval% chunk book earlyJobs 179 fourth 1 3 96 96) := by decide +kernel
private theorem part192 : chunk book earlyJobs 179 fourth 1 3 192 96 = (eval% chunk book earlyJobs 179 fourth 1 3 192 96) := by decide +kernel
private theorem part288 : chunk book earlyJobs 179 fourth 1 3 288 96 = (eval% chunk book earlyJobs 179 fourth 1 3 288 96) := by decide +kernel
private theorem part384 : chunk book earlyJobs 179 fourth 1 3 384 72 = (eval% chunk book earlyJobs 179 fourth 1 3 384 72) := by decide +kernel
theorem E00C1H3 : numerator 1 3 = (get (Rolling.lookup candidate78 1) 3 : ℤ) := by
  have h := glue 384 72 (glue 288 96 (glue 192 96 (glue 96 96 (part0) part96) part192) part288) part384
  exact (earlyDone fourth_eq h).trans (by decide +kernel)
#print axioms E00C1H3
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
