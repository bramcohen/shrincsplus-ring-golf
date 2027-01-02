import Uniform2752InteriorBandSieveBinsFastCheck
import Uniform2752InteriorBandSieveBinsData5Rows

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveBinsFastCheck

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem good20 : goodE 5 rows 2 0 = true :=
  goodEFast_sound (by decide +kernel)

theorem good21 : goodE 5 rows 2 1 = true :=
  goodEFast_sound (by decide +kernel)

theorem good22 : goodE 5 rows 2 2 = true :=
  goodEFast_sound (by decide +kernel)

end Uniform2752InteriorBandSieveBinsData5
