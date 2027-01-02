import Uniform2752InteriorBandSieveBinsData5Rows
import Uniform2752InteriorBandSieveBinsRect

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000000

theorem rect0_9_0 : goodRect 5 rows 0 9 0 = true := by
  decide +kernel

theorem rect0_9_1 : goodRect 5 rows 0 9 1 = true := by
  decide +kernel

theorem rect0_9_2 : goodRect 5 rows 0 9 2 = true := by
  decide +kernel

theorem rect0_10_0 : goodRect 5 rows 0 10 0 = true := by
  decide +kernel

theorem rect0_10_1 : goodRect 5 rows 0 10 1 = true := by
  decide +kernel

theorem rect0_10_2 : goodRect 5 rows 0 10 2 = true := by
  decide +kernel

theorem rect0_11_0 : goodRect 5 rows 0 11 0 = true := by
  decide +kernel

theorem rect0_11_1 : goodRect 5 rows 0 11 1 = true := by
  decide +kernel

theorem rect0_11_2 : goodRect 5 rows 0 11 2 = true := by
  decide +kernel

end Uniform2752InteriorBandSieveBinsData5
