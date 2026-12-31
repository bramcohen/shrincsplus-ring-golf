import LateDirectTables
import LateDirectBankSums

namespace Uniform2754.LateProduct.Fast.Bank.LateAxesControl2752
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem sum4_28_false :
    (Sums.test poolTable 4 28 false false &&
     Sums.test poolTable 4 28 false true) = true := by decide +kernel

#print axioms sum4_28_false

end Uniform2754.LateProduct.Fast.Bank.LateAxesControl2752
