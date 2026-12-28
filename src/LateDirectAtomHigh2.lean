import LateDirectAtomBank
import LateDirectTables

namespace Uniform2754.LateProduct.Fast.Bank.TermRows
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem atom2_5_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 false 5 = true := by decide +kernel

theorem atom2_5_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 true 5 = true := by decide +kernel

theorem atom2_6_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 false 6 = true := by decide +kernel

theorem atom2_6_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 true 6 = true := by decide +kernel

theorem atom2_7_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 false 7 = true := by decide +kernel

theorem atom2_7_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 true 7 = true := by decide +kernel

theorem atom2_8_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 false 8 = true := by decide +kernel

theorem atom2_8_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 true 8 = true := by decide +kernel

end Uniform2754.LateProduct.Fast.Bank.TermRows
