import LateDirectAtomBank
import LateDirectAtomRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows
open _root_.Uniform2754.LateProduct.Fast.Bank.Atoms
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem bank1_false_false_false :
    list concrete 1 false false false = rows 1 false false false := by decide +kernel

theorem bank1_false_false_true :
    list concrete 1 false false true = rows 1 false false true := by decide +kernel

theorem bank1_true_false_false :
    list concrete 1 true false false = rows 1 true false false := by decide +kernel

theorem bank1_true_false_true :
    list concrete 1 true false true = rows 1 true false true := by decide +kernel

theorem agrees1 : Agrees concrete 1 := by
  intro a j neg ha hj
  cases a <;> cases j <;> cases neg <;>
    simp_all only [Bool.false_eq_true, false_implies, true_implies,
      bank1_false_false_false,
      bank1_false_false_true,
      bank1_true_false_false,
      bank1_true_false_true] <;> omega

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows
