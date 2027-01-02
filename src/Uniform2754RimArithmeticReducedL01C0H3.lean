import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticReducedJoin
import Uniform2754RimArithmeticReducedBook
import Uniform2754RimArithmeticScaleJobInterface2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
open Pool
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private theorem part0 : chunk book jobs01 56 reducedFour.val 0 3 0 96 = (eval% chunk book jobs01 56 reducedFour.val 0 3 0 96) := by decide +kernel
private theorem part96 : chunk book jobs01 56 reducedFour.val 0 3 96 96 = (eval% chunk book jobs01 56 reducedFour.val 0 3 96 96) := by decide +kernel
private theorem part192 : chunk book jobs01 56 reducedFour.val 0 3 192 96 = (eval% chunk book jobs01 56 reducedFour.val 0 3 192 96) := by decide +kernel
private theorem part288 : chunk book jobs01 56 reducedFour.val 0 3 288 96 = (eval% chunk book jobs01 56 reducedFour.val 0 3 288 96) := by decide +kernel
private theorem part384 : chunk book jobs01 56 reducedFour.val 0 3 384 96 = (eval% chunk book jobs01 56 reducedFour.val 0 3 384 96) := by decide +kernel
private theorem part480 : chunk book jobs01 56 reducedFour.val 0 3 480 96 = (eval% chunk book jobs01 56 reducedFour.val 0 3 480 96) := by decide +kernel
private theorem part576 : chunk book jobs01 56 reducedFour.val 0 3 576 80 = (eval% chunk book jobs01 56 reducedFour.val 0 3 576 80) := by decide +kernel
theorem L01C0H3 : later (0, 1) 0 3 = 0x759cbbf9a61d61f3eb96e469b30502f429544d09bc07b23aa825a771af8b1a765b918d59f3b5a8a4108d0aee961d3a25f60b36ee7c89f5715aa49b0e33f3c1ee644ec74439cbfd58b1abae9dc2453d730f53af29d429d5d5ad8edd9aff57ba2cd2ba528cbd89a19b03943bca0f7f2f93b386c33eec85045faadbec38a08ef2d3260f09a58040ce946d7924ae8605ba5d282ca6852b134ad52bba5f76784554d4550ba6d25e4ef6f421a6da81d33254344bf1a8a5a08a64dbe369bce80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have h := glue 576 80 (glue 480 96 (glue 384 96 (glue 288 96 (glue 192 96 (glue 96 96 (part0) part96) part192) part288) part384) part480) part576
  exact (lateDone jobs01_eq jobs01_length h).trans (by decide +kernel)
#print axioms L01C0H3
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
