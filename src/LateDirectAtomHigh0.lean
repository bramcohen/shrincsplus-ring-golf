import LateDirectAtomBank
import LateDirectTables

namespace Uniform2754.LateProduct.Fast.Bank.TermRows
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem atom0_5_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 0)
      0 false 5 = true := by decide +kernel

theorem atom0_5_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 0)
      0 true 5 = true := by decide +kernel

theorem atom0_6_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 0)
      0 false 6 = true := by decide +kernel

theorem atom0_6_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 0)
      0 true 6 = true := by decide +kernel

theorem atom0_7_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 0)
      0 false 7 = true := by decide +kernel

theorem atom0_7_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 0)
      0 true 7 = true := by decide +kernel

theorem atom0_8_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 0)
      0 false 8 = true := by decide +kernel

theorem atom0_8_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 0)
      0 true 8 = true := by decide +kernel

end Uniform2754.LateProduct.Fast.Bank.TermRows
