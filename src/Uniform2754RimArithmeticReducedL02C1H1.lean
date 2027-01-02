import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticReducedJoin
import Uniform2754RimArithmeticReducedBook
import Uniform2754RimArithmeticScaleJobInterface2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
open Pool
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private theorem part0 : chunk book jobs02 56 reducedFour.val 1 1 0 96 = (eval% chunk book jobs02 56 reducedFour.val 1 1 0 96) := by decide +kernel
private theorem part96 : chunk book jobs02 56 reducedFour.val 1 1 96 96 = (eval% chunk book jobs02 56 reducedFour.val 1 1 96 96) := by decide +kernel
private theorem part192 : chunk book jobs02 56 reducedFour.val 1 1 192 96 = (eval% chunk book jobs02 56 reducedFour.val 1 1 192 96) := by decide +kernel
private theorem part288 : chunk book jobs02 56 reducedFour.val 1 1 288 96 = (eval% chunk book jobs02 56 reducedFour.val 1 1 288 96) := by decide +kernel
private theorem part384 : chunk book jobs02 56 reducedFour.val 1 1 384 96 = (eval% chunk book jobs02 56 reducedFour.val 1 1 384 96) := by decide +kernel
private theorem part480 : chunk book jobs02 56 reducedFour.val 1 1 480 96 = (eval% chunk book jobs02 56 reducedFour.val 1 1 480 96) := by decide +kernel
private theorem part576 : chunk book jobs02 56 reducedFour.val 1 1 576 96 = (eval% chunk book jobs02 56 reducedFour.val 1 1 576 96) := by decide +kernel
theorem L02C1H1 : later (0, 2) 1 1 = 0x1eb453a088e90ce4c87937565160f4271003cabd1ba847e1e92cebe93bccb73f0f7d399475abc4120fa66faa4927b7b4079b92c07410d7cf90936b5ca744b6701b1cd0b1dad27fb509956cd825e418e725a532227a48e67f547700f79f35198045b32cb1d9fac01ee246ee7972d5ff5a554542401eefd8cc21ed1aa212ac993325b65f366935f606e851e31ca05096c190d866a23d8f25280bf41ceb46c78fed6984e51d995becba81457d1399aeb441ab39e0eca2e606adbfd2e1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have h := glue 576 96 (glue 480 96 (glue 384 96 (glue 288 96 (glue 192 96 (glue 96 96 (part0) part96) part192) part288) part384) part480) part576
  exact (lateDone jobs02_eq jobs02_length h).trans (by decide +kernel)
#print axioms L02C1H1
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
