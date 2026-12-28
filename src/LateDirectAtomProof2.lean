import LateDirectAtomBank
import LateDirectAtomRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows
open _root_.Uniform2754.LateProduct.Fast.Bank.Atoms
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem bank2_false_false_false :
    list concrete 2 false false false = rows 2 false false false := by decide +kernel

theorem bank2_false_false_true :
    list concrete 2 false false true = rows 2 false false true := by decide +kernel

theorem bank2_false_true_false :
    list concrete 2 false true false = rows 2 false true false := by decide +kernel

theorem bank2_false_true_true :
    list concrete 2 false true true = rows 2 false true true := by decide +kernel

theorem bank2_true_false_false :
    list concrete 2 true false false = rows 2 true false false := by decide +kernel

theorem bank2_true_false_true :
    list concrete 2 true false true = rows 2 true false true := by decide +kernel

theorem bank2_true_true_false :
    list concrete 2 true true false = rows 2 true true false := by decide +kernel

theorem bank2_true_true_true :
    list concrete 2 true true true = rows 2 true true true := by decide +kernel

theorem agrees2 : Agrees concrete 2 := by
  intro a j neg ha hj
  cases a <;> cases j <;> cases neg <;>
    simp_all only [Bool.false_eq_true, false_implies, true_implies,
      bank2_false_false_false,
      bank2_false_false_true,
      bank2_false_true_false,
      bank2_false_true_true,
      bank2_true_false_false,
      bank2_true_false_true,
      bank2_true_true_false,
      bank2_true_true_true] <;> omega

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows
