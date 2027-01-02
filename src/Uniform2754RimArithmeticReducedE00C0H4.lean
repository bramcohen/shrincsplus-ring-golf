import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticReducedJoin
import Uniform2754RimArithmeticReducedBook
import Uniform2754RimArithmeticReducedFourth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
open Pool
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private theorem part0 : chunk book earlyJobs 179 fourth 0 4 0 96 = (eval% chunk book earlyJobs 179 fourth 0 4 0 96) := by decide +kernel
private theorem part96 : chunk book earlyJobs 179 fourth 0 4 96 96 = (eval% chunk book earlyJobs 179 fourth 0 4 96 96) := by decide +kernel
private theorem part192 : chunk book earlyJobs 179 fourth 0 4 192 96 = (eval% chunk book earlyJobs 179 fourth 0 4 192 96) := by decide +kernel
private theorem part288 : chunk book earlyJobs 179 fourth 0 4 288 96 = (eval% chunk book earlyJobs 179 fourth 0 4 288 96) := by decide +kernel
private theorem part384 : chunk book earlyJobs 179 fourth 0 4 384 72 = (eval% chunk book earlyJobs 179 fourth 0 4 384 72) := by decide +kernel
theorem part0 : chunk book earlyJobs 179 fourth 0 4 0 96 = 0x3ab4f69f6381d6a32c41dca328b02c33bb38c46aba5d4b923043ce869b044e49a5fee244a18bc3f0b8ee4e2191949b82e8a83abed050200faaca3738cb376ea9837333f9bff17d5c49b260e4d15f7ee68d65eb2856d79bdb3856aedef27a7dfc3f0013c7c03e422d3e1afcc4cbd77b3af84b55c3bf4dd2d16d779f2ceae354afe968a75d4cf092489c404c0b29d78c832e2f571968457c171d2d23e0aec0c19f42a73ea1cb6d6f7f627e7f1816d4b8878ec349e9c61be3032dfe549ccbf3cc4f116ba1ad784b64454c702c3f9161e1fae7a355a4a2a2c28a25eae0927a2639544279a5dac69d163422bebadb3a631f1e8c4c25598501f4d45d1cf8146f165e45c8373978718d6133c0cc6a8d0502312a8491976b7df78259eabd93c8f5e6443f6f7348675f631c13fb5b4412b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have h := glue 384 72 (glue 288 96 (glue 192 96 (glue 96 96 (part0) part96) part192) part288) part384
  exact (earlyDone fourth_eq h).trans (by decide +kernel)
#print axioms E00C0H4
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
