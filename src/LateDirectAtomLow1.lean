import LateDirectAtomBank
import LateDirectTables

namespace Uniform2754.LateProduct.Fast.Bank.TermRows
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem atom1_0_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 1)
      1 false 0 = true := by decide +kernel

theorem atom1_0_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 1)
      1 true 0 = true := by decide +kernel

theorem atom1_1_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 1)
      1 false 1 = true := by decide +kernel

theorem atom1_1_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 1)
      1 true 1 = true := by decide +kernel

theorem atom1_2_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 1)
      1 false 2 = true := by decide +kernel

theorem atom1_2_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 1)
      1 true 2 = true := by decide +kernel

theorem atom1_3_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 1)
      1 false 3 = true := by decide +kernel

theorem atom1_3_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 1)
      1 true 3 = true := by decide +kernel

theorem atom1_4_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 1)
      1 false 4 = true := by decide +kernel

theorem atom1_4_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 1)
      1 true 4 = true := by decide +kernel

end Uniform2754.LateProduct.Fast.Bank.TermRows
