import BinDifferences2752

namespace Uniform2752InteriorBandSieveBinsData8
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% sortedRows 8)

theorem rows_good : good 8 rows := by
  apply goodNine <;> decide +kernel

#print axioms rows_good

end Uniform2752InteriorBandSieveBinsData8
