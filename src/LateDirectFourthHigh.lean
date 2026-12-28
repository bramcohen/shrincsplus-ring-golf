import LateDirectTables
import LateDirectTermRows

namespace Uniform2754.LateProduct.Fast.Bank.TermRows
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option Elab.async false

theorem fourth_5_false :
    test detailTable poolTable last 3 false 5 = true := by decide +kernel

theorem fourth_5_true :
    test detailTable poolTable last 3 true 5 = true := by decide +kernel

theorem fourth_6_false :
    test detailTable poolTable last 3 false 6 = true := by decide +kernel

theorem fourth_6_true :
    test detailTable poolTable last 3 true 6 = true := by decide +kernel

theorem fourth_7_false :
    test detailTable poolTable last 3 false 7 = true := by decide +kernel

theorem fourth_7_true :
    test detailTable poolTable last 3 true 7 = true := by decide +kernel

theorem fourth_8_false :
    test detailTable poolTable last 3 false 8 = true := by decide +kernel

theorem fourth_8_true :
    test detailTable poolTable last 3 true 8 = true := by decide +kernel

end Uniform2754.LateProduct.Fast.Bank.TermRows
