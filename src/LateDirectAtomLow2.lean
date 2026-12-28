import LateDirectAtomBank
import LateDirectTables

namespace Uniform2754.LateProduct.Fast.Bank.TermRows
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem atom2_0_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 false 0 = true := by decide +kernel

theorem atom2_0_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 true 0 = true := by decide +kernel

theorem atom2_1_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 false 1 = true := by decide +kernel

theorem atom2_1_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 true 1 = true := by decide +kernel

theorem atom2_2_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 false 2 = true := by decide +kernel

theorem atom2_2_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 true 2 = true := by decide +kernel

theorem atom2_3_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 false 3 = true := by decide +kernel

theorem atom2_3_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 true 3 = true := by decide +kernel

theorem atom2_4_false :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 false 4 = true := by decide +kernel

theorem atom2_4_true :
    test detailTable poolTable (Atoms.digit Atoms.concrete 2)
      2 true 4 = true := by decide +kernel

end Uniform2754.LateProduct.Fast.Bank.TermRows
