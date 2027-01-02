import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticReducedJoin
import Uniform2754RimArithmeticReducedBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
open Pool
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private theorem part0 : chunk book literalJobs 56 reducedFour.val 0 4 0 96 = (eval% chunk book literalJobs 56 reducedFour.val 0 4 0 96) := by decide +kernel
private theorem part96 : chunk book literalJobs 56 reducedFour.val 0 4 96 96 = (eval% chunk book literalJobs 56 reducedFour.val 0 4 96 96) := by decide +kernel
private theorem part192 : chunk book literalJobs 56 reducedFour.val 0 4 192 96 = (eval% chunk book literalJobs 56 reducedFour.val 0 4 192 96) := by decide +kernel
private theorem part288 : chunk book literalJobs 56 reducedFour.val 0 4 288 96 = (eval% chunk book literalJobs 56 reducedFour.val 0 4 288 96) := by decide +kernel
private theorem part384 : chunk book literalJobs 56 reducedFour.val 0 4 384 72 = (eval% chunk book literalJobs 56 reducedFour.val 0 4 384 72) := by decide +kernel
theorem L00C0H4 : later (0, 0) 0 4 = 0x6fb2e4a53ceaa3f30e7f255701cf8508518b68d41319785bf312ed8f30f2c605084027441952cce125f6bb35a0304c17eddcdc5341b959844404029e385e1b08c082c06e43f69dca5b5aa091bc75b4d65b1a2e0849d87b05c29e11c5092d08c99c203125d87092446aff137718b693829676bc0b3d4be5603359a1a17afce2dcff17dcf38ee991503d2cc4608f14d9f610eac600bae38213299b9cd549a9029a8757c21c083125052ccf4fe80f877135cdcc21ef82fec68064007a46ce1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have h := glue 384 72 (glue 288 96 (glue 192 96 (glue 96 96 (part0) part96) part192) part288) part384
  exact (lateDone literalJobs_eq literalJobs_length h).trans (by decide +kernel)
#print axioms L00C0H4
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
