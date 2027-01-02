import Uniform2752InteriorBandSieveBinsData5Rows

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem rect2_0_0 : goodRect 5 rows 2 0 0 = true := checkRect 2 0 0

theorem rect2_0_1 : goodRect 5 rows 2 0 1 = true := checkRect 2 0 1

theorem rect2_0_2 : goodRect 5 rows 2 0 2 = true := checkRect 2 0 2

theorem rect2_1_0 : goodRect 5 rows 2 1 0 = true := checkRect 2 1 0

theorem rect2_1_1 : goodRect 5 rows 2 1 1 = true := checkRect 2 1 1

theorem rect2_1_2 : goodRect 5 rows 2 1 2 = true := checkRect 2 1 2

theorem rect2_2_0 : goodRect 5 rows 2 2 0 = true := checkRect 2 2 0

theorem rect2_2_1 : goodRect 5 rows 2 2 1 = true := checkRect 2 2 1

theorem rect2_2_2 : goodRect 5 rows 2 2 2 = true := checkRect 2 2 2

end Uniform2752InteriorBandSieveBinsData5
