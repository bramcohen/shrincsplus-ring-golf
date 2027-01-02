import Uniform2752InteriorBandSieveBinsData5Rows

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem rect0_3_0 : goodRect 5 rows 0 3 0 = true := checkRect 0 3 0

theorem rect0_3_1 : goodRect 5 rows 0 3 1 = true := checkRect 0 3 1

theorem rect0_3_2 : goodRect 5 rows 0 3 2 = true := checkRect 0 3 2

theorem rect0_4_0 : goodRect 5 rows 0 4 0 = true := checkRect 0 4 0

theorem rect0_4_1 : goodRect 5 rows 0 4 1 = true := checkRect 0 4 1

theorem rect0_4_2 : goodRect 5 rows 0 4 2 = true := checkRect 0 4 2

theorem rect0_5_0 : goodRect 5 rows 0 5 0 = true := checkRect 0 5 0

theorem rect0_5_1 : goodRect 5 rows 0 5 1 = true := checkRect 0 5 1

theorem rect0_5_2 : goodRect 5 rows 0 5 2 = true := checkRect 0 5 2

end Uniform2752InteriorBandSieveBinsData5
