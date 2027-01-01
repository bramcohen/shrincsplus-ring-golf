import LateDirectPoly29Core
import LateDirectTables

/-! Single-declaration `BoxPoly29` certificate for family `f = 5` (`b = 8`, `detailTable` + `poolTable`). -/
namespace Uniform2754.LateProduct.Fast.Poly29

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem tables5_ok : checkTables5 Bank.detailTable Bank.poolTable = true := by
  decide +kernel

#print axioms tables5_ok

end Uniform2754.LateProduct.Fast.Poly29
