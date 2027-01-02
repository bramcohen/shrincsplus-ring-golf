import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticReducedJoin
import Uniform2754RimArithmeticReducedBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
open Pool
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private theorem part0 : chunk book literalJobs 56 reducedFour.val 1 3 0 96 = (eval% chunk book literalJobs 56 reducedFour.val 1 3 0 96) := by decide +kernel
private theorem part96 : chunk book literalJobs 56 reducedFour.val 1 3 96 96 = (eval% chunk book literalJobs 56 reducedFour.val 1 3 96 96) := by decide +kernel
private theorem part192 : chunk book literalJobs 56 reducedFour.val 1 3 192 96 = (eval% chunk book literalJobs 56 reducedFour.val 1 3 192 96) := by decide +kernel
private theorem part288 : chunk book literalJobs 56 reducedFour.val 1 3 288 96 = (eval% chunk book literalJobs 56 reducedFour.val 1 3 288 96) := by decide +kernel
private theorem part384 : chunk book literalJobs 56 reducedFour.val 1 3 384 72 = (eval% chunk book literalJobs 56 reducedFour.val 1 3 384 72) := by decide +kernel
theorem L00C1H3 : later (0, 0) 1 3 = 0x11c296230199e3db70aeed3dc1d5f83899cc96881fd1f4ca89203e18816a96f8404fed6c61fcb96c74e013bbc5cd5a0a30e606acbcdde9765b4968a08b9897ed2f94eda5edc49f809b1de2de046e1b3486ddc40fbc11cf0c9ce2787509d6c89e4d34dea1a0422687d0bd10955a2d9214b386d744ca0119bed4fc85741a89d4ee9297e6bba6ea3232bae6ca2178663c30ed4f907d5142994734f8a53f92880392dc5e84ba488ec2f7563a9c8f930008b6ff1e6bd5a4f9e2241b8f593590659f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have h := glue 384 72 (glue 288 96 (glue 192 96 (glue 96 96 (part0) part96) part192) part288) part384
  exact (lateDone literalJobs_eq literalJobs_length h).trans (by decide +kernel)
#print axioms L00C1H3
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
