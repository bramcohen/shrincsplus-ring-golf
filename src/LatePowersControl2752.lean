import LateDirectTables
import LateDirectBankSums

namespace Uniform2754.LateProduct.Fast.Bank.LatePowersControl2752
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem sum4_28_true :
    (Sums.test poolTable 4 28 true false &&
     Sums.test poolTable 4 28 true true) = true := by decide +kernel

#print axioms sum4_28_true

end Uniform2754.LateProduct.Fast.Bank.LatePowersControl2752
