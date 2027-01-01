import LateDirectPoly29Core
import LateDirectTables

/-! Single-declaration `BoxPoly29` certificate for families `f = 0..4` (`detailTable` + `poolTable`). -/
namespace Uniform2754.LateProduct.Fast.Poly29

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem tables04_ok : checkTables04 Bank.detailTable Bank.poolTable = true := by
  decide +kernel

#print axioms tables04_ok

end Uniform2754.LateProduct.Fast.Poly29
