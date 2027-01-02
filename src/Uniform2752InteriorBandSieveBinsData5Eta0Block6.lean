import Uniform2752InteriorBandSieveBinsData5Rows
import Uniform2752InteriorBandSieveBinsRect

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem rect0_6_0 : goodRect 5 rows 0 6 0 = true := by
  rw [← cachedGoodRect_eq 5 rows 0 6 0 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect0_6_1 : goodRect 5 rows 0 6 1 = true := by
  rw [← cachedGoodRect_eq 5 rows 0 6 1 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect0_6_2 : goodRect 5 rows 0 6 2 = true := by
  rw [← cachedGoodRect_eq 5 rows 0 6 2 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect0_7_0 : goodRect 5 rows 0 7 0 = true := by
  rw [← cachedGoodRect_eq 5 rows 0 7 0 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect0_7_1 : goodRect 5 rows 0 7 1 = true := by
  rw [← cachedGoodRect_eq 5 rows 0 7 1 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect0_7_2 : goodRect 5 rows 0 7 2 = true := by
  rw [← cachedGoodRect_eq 5 rows 0 7 2 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect0_8_0 : goodRect 5 rows 0 8 0 = true := by
  rw [← cachedGoodRect_eq 5 rows 0 8 0 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect0_8_1 : goodRect 5 rows 0 8 1 = true := by
  rw [← cachedGoodRect_eq 5 rows 0 8 1 (by decide) packedWeights packedWeights_eq]
  decide +kernel

theorem rect0_8_2 : goodRect 5 rows 0 8 2 = true := by
  rw [← cachedGoodRect_eq 5 rows 0 8 2 (by decide) packedWeights packedWeights_eq]
  decide +kernel

end Uniform2752InteriorBandSieveBinsData5
