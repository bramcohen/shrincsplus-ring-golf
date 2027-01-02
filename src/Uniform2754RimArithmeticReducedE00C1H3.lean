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
theorem part0 : chunk book earlyJobs 179 fourth 1 3 0 96 = 0x10e97a002d5ae91ca308f867785deee8dd44a1dc154668512c17b0c1ff3525946dbe8033a70fba484536ce3d81abb550bc650663da62c758e0eabc69bd1f3c6bdc74834d54f180906442d50b6d95db79ed98310d528f51a34a67ccea6a1f769c845e3f1bcd130d736128a2f4d8f8e2eb3b089fdb16e08104b3070f31a12b51520072eb1a9b59c51cf737239fc43d7d6945adfd3c592a58d320250a4eee8832251ac34e3b0eefa4375e32d42d47792f7f252e8672624ed46c8389142c158a352708654b9a43429aa476b524cb03a7de52c17126d71daa15820ddecb7ec98707a5cd2cba00737d5d46c0d8238866af8f42b2c50bb564501619d7d022f72285d97ca110df97d3b3a1a49287634c8be45b271c935c096d24e4dd1d73fd1d5d7351099cf5fea6fe30184833603ab19100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have h := glue 384 72 (glue 288 96 (glue 192 96 (glue 96 96 (part0) part96) part192) part288) part384
  exact (earlyDone fourth_eq h).trans (by decide +kernel)
#print axioms E00C1H3
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
