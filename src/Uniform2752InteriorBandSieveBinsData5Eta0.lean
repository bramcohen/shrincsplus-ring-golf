import Uniform2752InteriorBandSieveBinsFastCheck
import Uniform2752InteriorBandSieveBinsData5Rows

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveBinsFastCheck

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem good00 : goodE 5 rows 0 0 = true :=
  goodEFast_sound (by decide +kernel)

theorem good01 : goodE 5 rows 0 1 = true :=
  goodEFast_sound (by decide +kernel)

theorem good02 : goodE 5 rows 0 2 = true :=
  goodEFast_sound (by decide +kernel)

end Uniform2752InteriorBandSieveBinsData5
