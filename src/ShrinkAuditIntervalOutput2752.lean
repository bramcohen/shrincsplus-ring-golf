import Uniform2754RimArithmeticEndIntervalOutput
import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticEndIntervalFill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.RowTrial
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

private def intervalRow (n c : ℕ) : List ℤ :=
  let d := 1070755200000^(78-n)
  ((lookup candidate78 c).take (n+1-c)).map fun x => Int.ofNat (x/d)

private def output28_0 : List ℤ := eval% intervalRow 28 0
private def output28_1 : List ℤ := eval% intervalRow 28 1
private def output28_2 : List ℤ := eval% intervalRow 28 2
private def output28_3 : List ℤ := eval% intervalRow 28 3
private def output28_4 : List ℤ := eval% intervalRow 28 4
private def output28_5 : List ℤ := eval% intervalRow 28 5
def out28 : Values := fun c h =>
  (([output28_0,output28_1,output28_2,output28_3,output28_4,output28_5][c]?).getD [])[h]?.getD 0
theorem sameOut28 : out28 = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.out28 := rfl
#print axioms sameOut28
private def output34_0 : List ℤ := eval% intervalRow 34 0
private def output34_1 : List ℤ := eval% intervalRow 34 1
private def output34_2 : List ℤ := eval% intervalRow 34 2
private def output34_3 : List ℤ := eval% intervalRow 34 3
private def output34_4 : List ℤ := eval% intervalRow 34 4
private def output34_5 : List ℤ := eval% intervalRow 34 5
def out34 : Values := fun c h =>
  (([output34_0,output34_1,output34_2,output34_3,output34_4,output34_5][c]?).getD [])[h]?.getD 0
theorem sameOut34 : out34 = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.out34 := rfl
#print axioms sameOut34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.RowTrial
