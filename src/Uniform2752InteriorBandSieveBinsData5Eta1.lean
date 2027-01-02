import Uniform2752InteriorBandSieveBinsFastCheck
import Uniform2752InteriorBandSieveBinsData5Rows

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveBinsFastCheck

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem good10 : goodE 5 rows 1 0 = true :=
  goodEFast_sound (by decide +kernel)

theorem good11 : goodE 5 rows 1 1 = true :=
  goodEFast_sound (by decide +kernel)

theorem good12 : goodE 5 rows 1 2 = true :=
  goodEFast_sound (by decide +kernel)

end Uniform2752InteriorBandSieveBinsData5
