import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticReducedJoin
import Uniform2754RimArithmeticReducedBook
import Uniform2754RimArithmeticScaleJobInterface2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
open Pool
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private theorem part0 : chunk book jobs01 56 reducedFour.val 1 2 0 96 = (eval% chunk book jobs01 56 reducedFour.val 1 2 0 96) := by decide +kernel
private theorem part96 : chunk book jobs01 56 reducedFour.val 1 2 96 96 = (eval% chunk book jobs01 56 reducedFour.val 1 2 96 96) := by decide +kernel
private theorem part192 : chunk book jobs01 56 reducedFour.val 1 2 192 96 = (eval% chunk book jobs01 56 reducedFour.val 1 2 192 96) := by decide +kernel
private theorem part288 : chunk book jobs01 56 reducedFour.val 1 2 288 96 = (eval% chunk book jobs01 56 reducedFour.val 1 2 288 96) := by decide +kernel
private theorem part384 : chunk book jobs01 56 reducedFour.val 1 2 384 96 = (eval% chunk book jobs01 56 reducedFour.val 1 2 384 96) := by decide +kernel
private theorem part480 : chunk book jobs01 56 reducedFour.val 1 2 480 96 = (eval% chunk book jobs01 56 reducedFour.val 1 2 480 96) := by decide +kernel
private theorem part576 : chunk book jobs01 56 reducedFour.val 1 2 576 80 = (eval% chunk book jobs01 56 reducedFour.val 1 2 576 80) := by decide +kernel
theorem L01C1H2 : later (0, 1) 1 2 = 0x19abb8de0f585af5b4c4eeb6f1da1d58d03a8c76accad189cf7e1adf66de10e653a3d27eb465e9c077f1a777192429e5ca9753f0aaf6408fb5b4bfe1a7beb8155df60e4ea8b7cb01032b777a22734b8c976076ed296d7f3d76e911a144131892118c1439cf828497c1194a05412680f5b305e2d599753894d88d4fbb4056418c0aa4cb97f26c82d3343a2e45772011972ba13349ee044d1127f201f9b7acca8b4aa412ec7583aec3ebb6b9bab9c00f0c2f8454db4ef20c80710ba3dbfd3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have h := glue 576 80 (glue 480 96 (glue 384 96 (glue 288 96 (glue 192 96 (glue 96 96 (part0) part96) part192) part288) part384) part480) part576
  exact (lateDone jobs01_eq jobs01_length h).trans (by decide +kernel)
#print axioms L01C1H2
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
