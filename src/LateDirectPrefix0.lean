import LateDirectTables
import LateDirectBankRows

namespace Uniform2754.LateProduct.Fast.Bank
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem root_ok : column detailTable 0 0 0 false = true := by decide +kernel

end Uniform2754.LateProduct.Fast.Bank
