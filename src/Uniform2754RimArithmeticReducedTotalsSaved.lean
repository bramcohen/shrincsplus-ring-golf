import Uniform2754RimArithmeticReducedFourth
import Uniform2754RimArithmeticReducedTotalsLate0
import Uniform2754RimArithmeticReducedTotalsLate1
import Uniform2754RimArithmeticReducedTotalsLate2
import Uniform2754RimArithmeticReducedTotalsLate3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
open Pool
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def stripeRhs {a b : ℤ} (_ : a = b) := b
private def step1 := save fourth (0, 0) 2 3 (stripeRhs StripeLate0c2)
private theorem ok1 : step1 = later := save_eq fourth_eq StripeLate0c2
private def step2 := save step1 (0, 0) 3 3 (stripeRhs StripeLate0c3)
private theorem ok2 : step2 = later := save_eq ok1 StripeLate0c3
private def step3 := save step2 (0, 0) 4 3 (stripeRhs StripeLate0c4)
private theorem ok3 : step3 = later := save_eq ok2 StripeLate0c4
private def step4 := save step3 (0, 0) 5 3 (stripeRhs StripeLate0c5)
private theorem ok4 : step4 = later := save_eq ok3 StripeLate0c5
private def step5 := save step4 (0, 1) 2 2 (stripeRhs StripeLate1c2)
private theorem ok5 : step5 = later := save_eq ok4 StripeLate1c2
private def step6 := save step5 (1, 0) 2 2 (stripeRhs StripeLate1c2)
private theorem ok6 : step6 = later := save_eq ok5 ((later_swap (0, 1) 2 2).trans StripeLate1c2)
private def step7 := save step6 (0, 1) 3 2 (stripeRhs StripeLate1c3)
private theorem ok7 : step7 = later := save_eq ok6 StripeLate1c3
private def step8 := save step7 (1, 0) 3 2 (stripeRhs StripeLate1c3)
private theorem ok8 : step8 = later := save_eq ok7 ((later_swap (0, 1) 3 2).trans StripeLate1c3)
private def step9 := save step8 (0, 1) 4 2 (stripeRhs StripeLate1c4)
private theorem ok9 : step9 = later := save_eq ok8 StripeLate1c4
private def step10 := save step9 (1, 0) 4 2 (stripeRhs StripeLate1c4)
private theorem ok10 : step10 = later := save_eq ok9 ((later_swap (0, 1) 4 2).trans StripeLate1c4)
private def step11 := save step10 (0, 1) 5 2 (stripeRhs StripeLate1c5)
private theorem ok11 : step11 = later := save_eq ok10 StripeLate1c5
private def step12 := save step11 (1, 0) 5 2 (stripeRhs StripeLate1c5)
private theorem ok12 : step12 = later := save_eq ok11 ((later_swap (0, 1) 5 2).trans StripeLate1c5)
private def step13 := save step12 (0, 2) 2 1 (stripeRhs StripeLate2c2)
private theorem ok13 : step13 = later := save_eq ok12 StripeLate2c2
private def step14 := save step13 (2, 0) 2 1 (stripeRhs StripeLate2c2)
private theorem ok14 : step14 = later := save_eq ok13 ((later_swap (0, 2) 2 1).trans StripeLate2c2)
private def step15 := save step14 (0, 2) 3 1 (stripeRhs StripeLate2c3)
private theorem ok15 : step15 = later := save_eq ok14 StripeLate2c3
private def step16 := save step15 (2, 0) 3 1 (stripeRhs StripeLate2c3)
private theorem ok16 : step16 = later := save_eq ok15 ((later_swap (0, 2) 3 1).trans StripeLate2c3)
private def step17 := save step16 (0, 2) 4 1 (stripeRhs StripeLate2c4)
private theorem ok17 : step17 = later := save_eq ok16 StripeLate2c4
private def step18 := save step17 (2, 0) 4 1 (stripeRhs StripeLate2c4)
private theorem ok18 : step18 = later := save_eq ok17 ((later_swap (0, 2) 4 1).trans StripeLate2c4)
private def step19 := save step18 (0, 2) 5 1 (stripeRhs StripeLate2c5)
private theorem ok19 : step19 = later := save_eq ok18 StripeLate2c5
private def step20 := save step19 (2, 0) 5 1 (stripeRhs StripeLate2c5)
private theorem ok20 : step20 = later := save_eq ok19 ((later_swap (0, 2) 5 1).trans StripeLate2c5)
private def step21 := save step20 (0, 3) 2 1 (stripeRhs StripeLate3c2)
private theorem ok21 : step21 = later := save_eq ok20 StripeLate3c2
private def step22 := save step21 (3, 0) 2 1 (stripeRhs StripeLate3c2)
private theorem ok22 : step22 = later := save_eq ok21 ((later_swap (0, 3) 2 1).trans StripeLate3c2)
private def step23 := save step22 (0, 3) 3 1 (stripeRhs StripeLate3c3)
private theorem ok23 : step23 = later := save_eq ok22 StripeLate3c3
private def step24 := save step23 (3, 0) 3 1 (stripeRhs StripeLate3c3)
private theorem ok24 : step24 = later := save_eq ok23 ((later_swap (0, 3) 3 1).trans StripeLate3c3)
private def step25 := save step24 (0, 3) 4 1 (stripeRhs StripeLate3c4)
private theorem ok25 : step25 = later := save_eq ok24 StripeLate3c4
private def step26 := save step25 (3, 0) 4 1 (stripeRhs StripeLate3c4)
private theorem ok26 : step26 = later := save_eq ok25 ((later_swap (0, 3) 4 1).trans StripeLate3c4)
private def step27 := save step26 (0, 3) 5 1 (stripeRhs StripeLate3c5)
private theorem ok27 : step27 = later := save_eq ok26 StripeLate3c5
private def step28 := save step27 (3, 0) 5 1 (stripeRhs StripeLate3c5)
private theorem ok28 : step28 = later := save_eq ok27 ((later_swap (0, 3) 5 1).trans StripeLate3c5)
def saved : Moments := step28
theorem saved_eq : saved = later := ok28
#print axioms ok1
#print axioms ok2
#print axioms ok3
#print axioms ok4
#print axioms ok5
#print axioms ok6
#print axioms ok7
#print axioms ok8
#print axioms ok9
#print axioms ok10
#print axioms ok11
#print axioms ok12
#print axioms ok13
#print axioms ok14
#print axioms ok15
#print axioms ok16
#print axioms ok17
#print axioms ok18
#print axioms ok19
#print axioms ok20
#print axioms ok21
#print axioms ok22
#print axioms ok23
#print axioms ok24
#print axioms ok25
#print axioms ok26
#print axioms ok27
#print axioms ok28
#print axioms saved_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
